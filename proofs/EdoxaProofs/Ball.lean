/-
The operations of `precise` on balls (runtime/bigint.cc: roundTo, moveTo, addBalls, edoxa_ball_*; lib/precise_reals.edoxa: min, max, sqrt).

`ball M R E` stands for the numbers in [M - R, M + R] * 2^E. The operations keep about P bits
of M, 32 of R, and round outwards; or they stop, and `approximate` runs again with more bits.

The model below is a program, line by line like the C++ code, but with integers without a limit
(see "Exponents" for why that is no difference). It says nothing of the arithmetic on limbs (runtime/mag.h, tested against GMP) and nothing of the
trial run, whose results are thrown away. `Compare.lean` runs it against the runtime.

The numbers in the balls are those of any ordered field K. The real numbers are one, and the
rationals another, so nothing about K is assumed that is not true of them.

* `round_sound`  what is in a ball is in the rounded one
* `add_sound`, `sub_sound`, `mul_sound`  if x and y are in two balls, the result of the
                 operation on x and y is in the ball that the runtime computes
* `div_sound`    the same for x / y, and y is not 0
* `min_sound`, `max_sound`  the same for the smaller and the larger one
* `sqrt_sound`   if y >= 0 and y * y = x, y is in the ball of `sqrt`; for x < 0 it holds 0
* `below_sound`  if `below` says true, x < y; if it says false, y <= x
* `rtest_sound`  if `rtest` answers left, x < b; if it answers right, a < x
* `add_fits`, `mul_fits`, `div_fits`, `sqrt_fits`  no exponent overflows in the runtime
* `eval_sound`   **the ball computed for an expression holds its value**
-/
namespace Edoxa.Ball
open Lean.Grind

structure Ball where
  m : Int
  r : Nat
  e : Int
  deriving DecidableEq, Repr

/-- Why an operation gives no ball. -/
inductive Stop where
  | tooFew
  | zeroDivisor
  | negative
  | tooLarge
  deriving DecidableEq, Repr

abbrev Result := Except Stop

/-! ### The model -/

/-- The length of a number in bits (`bitsOf`). -/
def len (n : Nat) : Int := if n = 0 then 0 else (n.log2 : Int) + 1

/-- m / 2^k, rounded down, also below 0 (`shifted` with -k). -/
def down (m : Int) (k : Nat) : Int := m / 2 ^ k

/-- The same, for running it: a power of a Nat takes much less time than one of an Int. -/
def downFast (m : Int) (k : Nat) : Int := m / (2 ^ k : Nat)
@[csimp] theorem down_fast : @down = @downFast := by
  funext m k; simp [down, downFast]

/-- r / 2^k, rounded up (`shiftedUp`). -/
def up (r k : Nat) : Nat := r / 2 ^ k + if r % 2 ^ k = 0 then 0 else 1

/-- The last k digits are cut off. -/
def cut (b : Ball) (k : Nat) : Ball :=
  { m := down b.m k
    r := if b.r = 0 ∧ b.m % 2 ^ k = 0 then 0 else up b.r k + 1
    e := b.e + k }

/-- The end of `roundTo`: a ball that says next to nothing stops the run. -/
def check (c : Ball) : Result Ball :=
  if c.r ≠ 0 ∧ 0 < len c.r + c.e ∧ c.m.natAbs ≤ c.r + c.r then .error .tooFew else .ok c

/-- `roundTo`. -/
def round (b : Ball) (p : Int) : Result Ball :=
  let k := Max.max (len b.m.natAbs - p) (len b.r - 32)
  check (if 0 < k then cut b k.toNat else b)

def Ball.isZero (b : Ball) : Prop := b.m = 0 ∧ b.r = 0
instance (b : Ball) : Decidable b.isZero := inferInstanceAs (Decidable (_ ∧ _))

/-- `moveTo`: the same with the exponent e, or a little wider. -/
def move (b : Ball) (e : Int) : Ball :=
  let k := b.e - e
  if b.isZero then { b with e := e }
  else if 0 ≤ k then { m := b.m * 2 ^ k.toNat, r := b.r * 2 ^ k.toNat, e := e }
  else { m := down b.m (-k).toNat, r := up b.r (-k).toNat + 1, e := e }

/-- The exponent for both numbers, in `addBalls` and in `aligned` of the library. -/
def common (x y : Ball) (p : Int) : Int :=
  if x.isZero then y.e else if y.isZero then x.e
  else Max.max (Min.min x.e y.e) (Max.max (x.e + len x.m.natAbs) (y.e + len y.m.natAbs) - p - 2)

/-- `addBalls`. -/
def add (x y : Ball) (p : Int) : Result Ball :=
  let e := common x y p
  round { m := (move x e).m + (move y e).m, r := (move x e).r + (move y e).r, e := e } p

def neg (x : Ball) : Ball := { x with m := -x.m }
def abs (x : Ball) : Ball := { x with m := x.m.natAbs }
def sub (x y : Ball) (p : Int) : Result Ball := add x (neg y) p

/-- `edoxa_ball_mul`. -/
def mul (x y : Ball) (p : Int) : Result Ball :=
  round { m := x.m * y.m, r := x.m.natAbs * y.r + y.m.natAbs * x.r + x.r * y.r, e := x.e + y.e } p

/-- `goodBits`: how many bits of a quotient mean something, if b is an operand. -/
def goodBits (b : Ball) (p : Int) : Int := if b.r = 0 then p else Min.min p (len b.m.natAbs - len b.r + 34)

/-- `edoxa_ball_div`. -/
def div (x y : Ball) (p : Int) : Result Ball :=
  if y.isZero then .error .zeroDivisor
  else if y.m.natAbs ≤ y.r then .error .tooFew
  else
    let k := (Max.max 0 (Min.min (goodBits x p) (goodBits y p) + len y.m.natAbs - len x.m.natAbs + 2)).toNat
    let a := x.m * 2 ^ k
    let t := (x.m.natAbs * y.r + y.m.natAbs * x.r) * 2 ^ k
    let d := y.m.natAbs * (y.m.natAbs - y.r)
    round { m := a.tdiv y.m
            r := (t / d + if t % d = 0 then 0 else 1) + if a.tmod y.m = 0 then 0 else 1
            e := x.e - y.e - k } p

/-- An `int` (`precise N`). -/
def lit (n : Int) : Ball := { m := n, r := 0, e := 0 }

/-- `between_ends`: the numbers in [a, b] * 2^e. -/
def between (a b e p : Int) : Result Ball := round { m := a + b, r := (b - a).toNat, e := e - 1 } p

def min (x y : Ball) (p : Int) : Result Ball :=
  let e := common x y p
  let u := move x e
  let v := move y e
  between (Min.min (u.m - u.r) (v.m - v.r)) (Min.min (u.m + u.r) (v.m + v.r)) e p

def max (x y : Ball) (p : Int) : Result Ball := do .ok (neg (← min (neg x) (neg y) p))

/-- `sqrt`. A number that may be a little below 0 counts as 0 there. -/
def sqrt (x : Ball) (p : Int) : Result Ball :=
  if x.m + x.r < 0 then .error .negative
  else
    let k := 2 * Max.max 0 (p - len x.m.natAbs / 2 + 2) + x.e % 2
    let f := (x.e - k) / 2
    if x.m < x.r then between 0 (Nat.sqrt ((x.m + x.r).toNat * 2 ^ k.toNat) + 1 : Nat) f p
    else if x.m = 0 then .ok { m := 0, r := 0, e := 0 }
    else
      let a := x.m.toNat * 2 ^ k.toNat
      let s := Nat.sqrt a
      round { m := s, r := (x.r * 2 ^ k.toNat + s - 1) / s + (if s * s = a then 0 else 1), e := f } p

/-- `below` of lib/precise_reals.edoxa. -/
def below (x y : Ball) (p : Int) : Result Bool := do
  let d ← sub x y p
  if d.m + d.r < 0 then .ok true else if (d.r : Int) ≤ d.m then .ok false else .error .tooFew

inductive Side where
  | left
  | right

/-- The answers of `rtest a b x`, where a and b are the balls of the two bounds. -/
def rtest (a b x : Ball) (p : Int) : Result (Side → Prop) := do
  let u ← sub x b p
  let v ← sub x a p
  if 0 ≤ u.m + u.r ∧ v.m - v.r ≤ 0 then .error .tooFew
  else .ok fun
    | .left => u.m + u.r < 0
    | .right => 0 < v.m - v.r

/-! ### Exponents

The runtime adds exponents as numbers of 64 bits. No ball has one beyond `maxExponent`, and no length or number of bits reaches
2^33 (an integer has less than 2^31 bits). Then nothing that the operations compute with exponents overflows. -/

def maxExponent : Int := 2 ^ 62 - 2 ^ 40
def Fits (i : Int) : Prop := -2 ^ 63 ≤ i ∧ i < 2 ^ 63
def Small (e : Int) : Prop := -maxExponent ≤ e ∧ e ≤ maxExponent
def Short (n : Int) : Prop := 0 ≤ n ∧ n < 2 ^ 33

/-- `addBalls`: the ends of both numbers, the common exponent, and how far both are moved. -/
theorem add_fits {e f l n p : Int} (he : Small e) (hf : Small f) (hl : Short l) (hn : Short n) (hp : Short p) :
    let g := Max.max (Min.min e f) (Max.max (e + l) (f + n) - p - 2)
    Fits (e + l) ∧ Fits (f + n) ∧ Fits (Max.max (e + l) (f + n) - p - 2) ∧ Fits g ∧ Fits (e - g) ∧ Fits (f - g) := by
  simp only [Small, Short, Fits, maxExponent] at *
  omega

/-- `edoxa_ball_mul`, and then the k and the length of the error in `roundTo`. -/
theorem mul_fits {e f k n : Int} (he : Small e) (hf : Small f) (hk : Short k) (hn : Short n) :
    Fits (e + f) ∧ Fits (e + f + k) ∧ Fits (n + (e + f + k)) := by
  simp only [Small, Short, Fits, maxExponent] at *
  omega

/-- `edoxa_ball_div`: the digits added to the dividend, and the exponent. Here p may be `goodBits`. -/
theorem div_fits {e f l n p : Int} (he : Small e) (hf : Small f) (hl : Short l) (hn : Short n)
    (hp : -2 ^ 33 ≤ p ∧ p < 2 ^ 33) :
    let k := Max.max 0 (p + n - l + 2)
    Fits (p + n - l + 2) ∧ Fits (-f) ∧ Fits (e + -f) ∧ Fits (e + -f + -k) := by
  simp only [Small, Short, Fits, maxExponent] at *
  omega

/-- `sqrt` of the library: the digits added, and the exponent. -/
theorem sqrt_fits {e l p : Int} (he : Small e) (hl : Short l) (hp : Short p) :
    let k := 2 * Max.max 0 (p - l / 2 + 2) + e % 2
    0 ≤ k ∧ Fits k ∧ Fits (e - k) ∧ Fits ((e - k) / 2 - 1) := by
  simp only [Small, Short, Fits, maxExponent] at *
  omega

/-! ### Numbers in a ball -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- x is in [M - R, M + R] * 2^E. -/
def Holds (x : K) (b : Ball) : Prop :=
  ((b.m - b.r : Int) : K) * 2 ^ b.e ≤ x ∧ x ≤ ((b.m + b.r : Int) : K) * 2 ^ b.e

theorem two_ne : (2 : K) ≠ 0 := by grind

theorem pow_pos (n : Nat) : (0 : K) < 2 ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem zpow_pos (e : Int) : (0 : K) < 2 ^ e := by
  have h : (2 : K) ^ e * 2 ^ (-e) = 1 := by
    rw [← Field.zpow_add two_ne, Int.add_right_neg, Field.zpow_zero]
  cases e with
  | ofNat n => rw [Int.ofNat_eq_natCast, Field.zpow_natCast]; exact pow_pos n
  | negSucc n =>
    have p : (0 : K) < 2 ^ (-(Int.negSucc n)) := by
      rw [Int.neg_negSucc, Field.zpow_natCast]; exact pow_pos _
    rcases OrderedRing.mul_pos_iff.mp (show (0 : K) < 2 ^ (Int.negSucc n) * 2 ^ (-(Int.negSucc n)) by grind) with h | h
    · exact h.1
    · grind

theorem le_cast {a b : Int} (h : a ≤ b) : (a : K) ≤ (b : K) := by
  have := OrderedRing.nonneg_intCast_of_nonneg (R := K) (b - a) (by omega)
  rw [Ring.intCast_sub] at this
  grind

theorem lt_cast {a b : Int} (h : a < b) : (a : K) < (b : K) := by
  have := OrderedRing.pos_intCast_of_pos (R := K) (b - a) (by omega)
  rw [Ring.intCast_sub] at this
  grind

theorem cast_pow (k : Nat) : (((2 : Int) ^ k : Int) : K) = 2 ^ k := by
  rw [Ring.intCast_pow]; congr 1; exact Ring.intCast_ofNat 2

theorem le_of_mul {a b p : K} (hp : 0 < p) (h : a * p ≤ b * p) : a ≤ b := by
  apply Classical.byContradiction
  intro n
  have := OrderedRing.mul_pos (show 0 < a - b by grind) hp
  grind

/-- The form used in the proofs: x = u * 2^E with u in [M - R, M + R]. -/
theorem holds_iff {x : K} {b : Ball} :
    Holds x b ↔ ∃ u : K, x = u * 2 ^ b.e ∧ (b.m : K) - ((b.r : Int) : K) ≤ u ∧ u ≤ (b.m : K) + ((b.r : Int) : K) := by
  have p := zpow_pos (K := K) b.e
  unfold Holds
  rw [Ring.intCast_sub, Ring.intCast_add]
  constructor
  · intro ⟨h1, h2⟩
    have hx : x = x / 2 ^ b.e * 2 ^ b.e := by rw [Field.div_mul_cancel]; grind
    refine ⟨x / 2 ^ b.e, hx, le_of_mul p ?_, le_of_mul p ?_⟩
    · rw [← hx]; exact h1
    · rw [← hx]; exact h2
  · rintro ⟨u, rfl, h1, h2⟩
    exact ⟨OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind), OrderedRing.mul_le_mul_of_nonneg_right h2 (by grind)⟩

/-! ### Rounding -/

theorem up_le (r k : Nat) : r ≤ up r k * 2 ^ k := by
  unfold up
  have h := Nat.div_add_mod r (2 ^ k)
  have l := Nat.mod_lt r (Nat.two_pow_pos k)
  rw [Nat.mul_comm] at h
  split
  · rw [Nat.add_zero]; omega
  · rw [Nat.add_mul]; omega

theorem down_le (m : Int) (k : Nat) : down m k * 2 ^ k ≤ m ∧ m < down m k * 2 ^ k + 2 ^ k := by
  have p : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have h := Int.mul_ediv_add_emod m (2 ^ k)
  have := Int.emod_nonneg m (Int.ne_of_gt p)
  have := Int.emod_lt_of_pos m p
  rw [Int.mul_comm] at h
  unfold down
  omega

/-- m and r divided by 2^k, where the new ball is wide enough. -/
theorem scale {x : K} {b : Ball} {m' : Int} {r' k : Nat} (h : Holds x b)
    (lo : (m' - r') * 2 ^ k ≤ b.m - b.r) (hi : b.m + b.r ≤ (m' + r') * 2 ^ k) :
    Holds x { m := m', r := r', e := b.e + k } := by
  have p := Std.le_of_lt (zpow_pos (K := K) b.e)
  have lo := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) lo) p
  have hi := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) hi) p
  rw [Ring.intCast_mul, cast_pow] at lo hi
  unfold Holds at *
  simp only [Field.zpow_add two_ne, Field.zpow_natCast]
  grind

theorem cut_holds {x : K} {b : Ball} (h : Holds x b) (k : Nat) : Holds x (cut b k) := by
  have d := down_le b.m k
  have u := up_le b.r k
  have u : (b.r : Int) ≤ up b.r k * 2 ^ k := by exact_mod_cast u
  unfold cut
  split
  · next z =>
    have e : down b.m k * 2 ^ k = b.m := by
      have := Int.mul_ediv_add_emod b.m (2 ^ k)
      rw [Int.mul_comm] at this; unfold down; omega
    apply scale h <;> simp [e, z.1]
  · apply scale h
    · simp only [Int.natCast_add, Int.sub_mul, Int.add_mul]; omega
    · simp only [Int.natCast_add, Int.add_mul]; omega

theorem check_ok {c d : Ball} (h : check c = .ok d) : c = d := by
  unfold check at h
  split at h
  · cases h
  · exact Except.ok.inj h

theorem round_sound {x : K} {b c : Ball} {p : Int} (h : Holds x b) (r : round b p = .ok c) : Holds x c := by
  rw [← check_ok r]
  split
  · exact cut_holds h _
  · exact h

/-! ### Sum and difference -/

theorem move_holds {x : K} {b : Ball} (h : Holds x b) (e : Int) : Holds x (move b e) := by
  unfold move
  dsimp only
  split
  · next z =>
    unfold Holds at *
    simp only [z.1, z.2] at *
    have : ((0 : Int) : K) = 0 := Ring.intCast_zero
    simp_all [Semiring.zero_mul]
  · split
    · next k =>
      have he : b.e = e + ((b.e - e).toNat : Int) := by omega
      unfold Holds at *
      rw [he, Field.zpow_add two_ne, Field.zpow_natCast] at h
      simp only [Ring.intCast_sub, Ring.intCast_add, Int.natCast_mul, Int.natCast_pow, Ring.intCast_mul, Int.cast_ofNat_Int, cast_pow] at *
      grind
    · have he : e = b.e + ((-(b.e - e)).toNat : Int) := by omega
      have d := down_le b.m (-(b.e - e)).toNat
      have u : (b.r : Int) ≤ up b.r (-(b.e - e)).toNat * 2 ^ (-(b.e - e)).toNat := by exact_mod_cast up_le b.r _
      have := scale (m' := down b.m (-(b.e - e)).toNat) (r' := up b.r (-(b.e - e)).toNat + 1) (k := (-(b.e - e)).toNat) h
        (by simp only [Int.natCast_add, Int.sub_mul, Int.add_mul]; omega)
        (by simp only [Int.natCast_add, Int.add_mul]; omega)
      rw [← he] at this
      exact this

theorem move_e (b : Ball) (e : Int) : (move b e).e = e := by
  unfold move; dsimp only; split
  · rfl
  · split <;> rfl

theorem add_sound {x y : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b)
    (r : add a b p = .ok c) : Holds (x + y) c := by
  simp only [add] at r
  refine round_sound ?_ r
  generalize common a b p = e
  have h1 := move_holds hx e
  have h2 := move_holds hy e
  unfold Holds at *
  rw [move_e] at h1 h2
  simp only [Ring.intCast_sub, Ring.intCast_add, Int.natCast_add] at *
  grind

theorem neg_sound {x : K} {a : Ball} (h : Holds x a) : Holds (-x) (neg a) := by
  unfold Holds neg at *
  simp only [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_neg] at *
  grind

theorem sub_sound {x y : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b)
    (r : sub a b p = .ok c) : Holds (x - y) c := by
  have := add_sound hx (neg_sound hy) r
  rwa [← Ring.sub_eq_add_neg] at this

/-- The ball of the absolute value holds x or -x, whichever is not negative. -/
theorem abs_sound {x y : K} {a : Ball} (h : Holds x a) (hy : 0 ≤ y) (e : y = x ∨ y = -x) : Holds y (abs a) := by
  have n := neg_sound h
  have p := zpow_pos (K := K) a.e
  -- y is in the ball of |M| or in that of -|M|, and then its lower end is below 0 and y below the upper one
  have key : Holds y { a with m := a.m.natAbs } ∨ Holds y { a with m := -(a.m.natAbs : Int) } := by
    rcases Int.natAbs_eq a.m with s | s <;> rcases e with rfl | rfl
    · left; rw [← s]; exact h
    · right; rw [← s]; exact n
    · right; rw [← s]; exact h
    · left; have : (a.m.natAbs : Int) = -a.m := by omega
      rw [this]; exact n
  rcases key with k | k
  · exact k
  · have z : (0 : K) ≤ ((a.m.natAbs : Int) : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    have z := OrderedRing.mul_nonneg z (Std.le_of_lt p)
    unfold Holds abs at *
    simp only [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_neg] at *
    grind

/-! ### Product -/

theorem natAbs_bounds (m : Int) : -(((m.natAbs : Int)) : K) ≤ (m : K) ∧ (m : K) ≤ ((m.natAbs : Int) : K) := by
  constructor
  · rw [← Ring.intCast_neg]; exact le_cast (by omega)
  · exact le_cast (by omega)

theorem mul_bound {a b A B : K} (h1 : -A ≤ a) (h2 : a ≤ A) (h3 : -B ≤ b) (h4 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have p1 := OrderedRing.mul_nonneg (show 0 ≤ A - a by grind) (show 0 ≤ B + b by grind)
  have p2 := OrderedRing.mul_nonneg (show 0 ≤ A + a by grind) (show 0 ≤ B - b by grind)
  have p3 := OrderedRing.mul_nonneg (show 0 ≤ A - a by grind) (show 0 ≤ B - b by grind)
  have p4 := OrderedRing.mul_nonneg (show 0 ≤ A + a by grind) (show 0 ≤ B + b by grind)
  constructor <;> grind

theorem mul_sound {x y : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b)
    (r : mul a b p = .ok c) : Holds (x * y) c := by
  refine round_sound ?_ r
  obtain ⟨u, rfl, u1, u2⟩ := holds_iff.mp hx
  obtain ⟨v, rfl, v1, v2⟩ := holds_iff.mp hy
  refine holds_iff.mpr ⟨u * v, ?_, ?_⟩
  · simp only [Field.zpow_add two_ne]; grind
  · have ma := natAbs_bounds (K := K) a.m
    have mb := natAbs_bounds (K := K) b.m
    simp only [Int.natCast_add, Int.natCast_mul, Ring.intCast_add, Ring.intCast_mul]
    generalize ((a.m.natAbs : Int) : K) = M at *
    generalize ((b.m.natAbs : Int) : K) = N at *
    -- u v - M N = M (v - N) + N (u - M) + (u - M) (v - N)
    have h1 := mul_bound ma.1 ma.2 (show -((b.r : Int) : K) ≤ v - b.m by grind) (show v - b.m ≤ ((b.r : Int) : K) by grind)
    have h2 := mul_bound mb.1 mb.2 (show -((a.r : Int) : K) ≤ u - a.m by grind) (show u - a.m ≤ ((a.r : Int) : K) by grind)
    have h3 := mul_bound (show -((a.r : Int) : K) ≤ u - a.m by grind) (show u - a.m ≤ ((a.r : Int) : K) by grind)
      (show -((b.r : Int) : K) ≤ v - b.m by grind) (show v - b.m ≤ ((b.r : Int) : K) by grind)
    constructor <;> grind

/-! ### Quotient -/

theorem ceil_le (t d : Nat) (h : 0 < d) : t ≤ (t / d + if t % d = 0 then 0 else 1) * d := by
  have e := Nat.div_add_mod t d
  have l := Nat.mod_lt t h
  rw [Nat.mul_comm] at e
  split
  · rw [Nat.add_zero]; omega
  · rw [Nat.add_mul]; omega

/-- |v| is at least |N| - S, and v has the sign of N. -/
theorem divisor {v : K} {n : Int} {s : Nat} (h : s < n.natAbs) (h1 : (n : K) - ((s : Int) : K) ≤ v)
    (h2 : v ≤ (n : K) + ((s : Int) : K)) : ((n.natAbs * (n.natAbs - s) : Nat) : Int) ≤ v * (n : K) := by
  have c : ((n.natAbs * (n.natAbs - s) : Nat) : Int) = (n.natAbs : Int) * ((n.natAbs : Int) - s) := by
    rw [Int.natCast_mul, Int.natCast_sub (Nat.le_of_lt h)]
  rw [c, Ring.intCast_mul, Ring.intCast_sub]
  rcases (by omega : n < 0 ∨ 0 ≤ n) with g | g
  · have e : (n.natAbs : Int) = -n := by omega
    rw [e, Ring.intCast_neg]
    have q := lt_cast (K := K) g
    rw [Ring.intCast_zero] at q
    have := OrderedRing.mul_nonneg (show 0 ≤ -(n : K) by grind) (show 0 ≤ (n : K) + ((s : Int) : K) - v by grind)
    grind
  · have e : (n.natAbs : Int) = n := by omega
    rw [e]
    have q := le_cast (K := K) g
    rw [Ring.intCast_zero] at q
    have := OrderedRing.mul_nonneg q (show 0 ≤ v - ((n : K) - ((s : Int) : K)) by grind)
    grind

/-- What `div` cuts off is less than 1. -/
theorem tdiv_near {a n : Int} (h : n ≠ 0) :
    ∃ g : K, (a : K) = ((a.tdiv n : Int) : K) * n + g * n ∧
      -(((if a.tmod n = 0 then 0 else 1 : Nat) : Int) : K) ≤ g ∧ g ≤ (((if a.tmod n = 0 then 0 else 1 : Nat) : Int) : K) := by
  have hn : (n : K) ≠ 0 := by
    intro z
    rcases Int.lt_or_gt_of_ne h with q | q
    · have := lt_cast (K := K) q; rw [Ring.intCast_zero] at this; grind
    · have := lt_cast (K := K) q; rw [Ring.intCast_zero] at this; grind
  have e : (a : K) = ((a.tdiv n : Int) : K) * n + ((a.tmod n : Int) : K) := by
    rw [← Ring.intCast_mul, ← Ring.intCast_add]
    congr 1
    have := Int.mul_tdiv_add_tmod a n
    rw [Int.mul_comm] at this; exact this.symm
  refine ⟨((a.tmod n : Int) : K) / n, ?_, ?_⟩
  · rw [Field.div_mul_cancel hn]; exact e
  · split
    · next z =>
      rw [z]
      have : ((0 : Int) : K) = 0 := Ring.intCast_zero
      have : (((0 : Nat) : Int) : K) = 0 := Ring.intCast_zero
      have : (0 : K) / n = 0 := by rw [Field.div_eq_mul_inv, Semiring.zero_mul]
      grind
    · have o : (((1 : Nat) : Int) : K) = 1 := Ring.intCast_one
      have l : (a.tmod n).natAbs < n.natAbs := by
        rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
      have c := Field.div_mul_cancel (x := ((a.tmod n : Int) : K)) hn
      rw [o]
      generalize ((a.tmod n : Int) : K) / n = g at *
      rcases Int.lt_or_gt_of_ne h with q | q
      · have q' := lt_cast (K := K) q; rw [Ring.intCast_zero] at q'
        have l1 := le_cast (K := K) (show n ≤ a.tmod n by omega)
        have l2 := le_cast (K := K) (show a.tmod n ≤ -n by omega)
        rw [Ring.intCast_neg] at l2
        constructor
        · exact le_of_mul (p := -(n : K)) (by grind) (by grind)
        · exact le_of_mul (p := -(n : K)) (by grind) (by grind)
      · have q' := lt_cast (K := K) q; rw [Ring.intCast_zero] at q'
        have l1 := le_cast (K := K) (show -n ≤ a.tmod n by omega)
        have l2 := le_cast (K := K) (show a.tmod n ≤ n by omega)
        rw [Ring.intCast_neg] at l1
        constructor
        · exact le_of_mul (p := (n : K)) (by grind) (by grind)
        · exact le_of_mul (p := (n : K)) (by grind) (by grind)

theorem div_sound {x y : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b)
    (r : div a b p = .ok c) : y ≠ 0 ∧ Holds (x / y) c := by
  simp only [div] at r
  split at r
  · cases r
  split at r
  · cases r
  next hs =>
  have hs : b.r < b.m.natAbs := by omega
  obtain ⟨u, rfl, u1, u2⟩ := holds_iff.mp hx
  obtain ⟨v, rfl, v1, v2⟩ := holds_iff.mp hy
  have D := divisor hs v1 v2
  have dpos : 0 < b.m.natAbs * (b.m.natAbs - b.r) := Nat.mul_pos (by omega) (by omega)
  have D0 := lt_cast (K := K) (show (0 : Int) < ((b.m.natAbs * (b.m.natAbs - b.r) : Nat) : Int) by omega)
  rw [Ring.intCast_zero] at D0
  have hn : b.m ≠ 0 := by omega
  have vn : v ≠ 0 := by intro z; rw [z, Semiring.zero_mul] at D; grind
  have p2 := zpow_pos (K := K) b.e
  have yn : v * 2 ^ b.e ≠ 0 := by
    intro z; rcases Field.of_mul_eq_zero z with z | z <;> grind
  refine ⟨yn, round_sound ?_ r⟩
  generalize (Max.max 0 (Min.min (goodBits a p) (goodBits b p) + len b.m.natAbs - len a.m.natAbs + 2)).toNat = k
  have P := pow_pos (K := K) k
  refine holds_iff.mpr ⟨u * 2 ^ k / v, ?_, ?_⟩
  · -- the exponents
    have e : (2 : K) ^ a.e = 2 ^ (a.e - b.e - k) * 2 ^ b.e * 2 ^ k := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    have c1 := Field.div_mul_cancel (x := u * 2 ^ a.e) yn
    have c2 := Field.div_mul_cancel (x := u * 2 ^ k) vn
    have : (u * 2 ^ a.e / (v * 2 ^ b.e) - u * 2 ^ k / v * 2 ^ (a.e - b.e - k)) * (v * 2 ^ b.e) = 0 := by
      grind
    rcases Field.of_mul_eq_zero this with z | z
    · grind
    · exact absurd z yn
  · obtain ⟨g, ge, g1, g2⟩ := tdiv_near (K := K) (a := a.m * 2 ^ k) hn
    have w := Field.div_mul_cancel (x := u * 2 ^ k) vn
    have t := le_cast (K := K) (Int.ofNat_le.mpr (ceil_le ((a.m.natAbs * b.r + b.m.natAbs * a.r) * 2 ^ k) _ dpos))
    have ma := natAbs_bounds (K := K) a.m
    have mb := natAbs_bounds (K := K) b.m
    have h1 := mul_bound ma.1 ma.2 (show -((b.r : Int) : K) ≤ v - b.m by grind) (show v - b.m ≤ ((b.r : Int) : K) by grind)
    have h2 := mul_bound mb.1 mb.2 (show -((a.r : Int) : K) ≤ u - a.m by grind) (show u - a.m ≤ ((a.r : Int) : K) by grind)
    generalize hc : (if (a.m * 2 ^ k).tmod b.m = 0 then 0 else 1 : Nat) = c at *
    generalize ht : ((a.m.natAbs * b.r + b.m.natAbs * a.r) * 2 ^ k / (b.m.natAbs * (b.m.natAbs - b.r)) +
      if (a.m.natAbs * b.r + b.m.natAbs * a.r) * 2 ^ k % (b.m.natAbs * (b.m.natAbs - b.r)) = 0 then 0 else 1 : Nat) = t' at *
    have t0 : (0 : K) ≤ ((t' : Int) : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    rw [Int.natCast_mul t'] at t
    generalize ((b.m.natAbs * (b.m.natAbs - b.r) : Nat) : Int) = d at *
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Ring.intCast_add, Ring.intCast_mul, cast_pow] at *
    generalize ((a.m.natAbs : Int) : K) = M at *
    generalize ((b.m.natAbs : Int) : K) = N at *
    generalize (((a.m * 2 ^ k).tdiv b.m : Int) : K) = q at *
    generalize (2 : K) ^ k = Q at *
    generalize u * Q / v = W at *
    -- a = W - q - g is the distance of the true quotient to M / N, and a * (v * n) = 2^k * (u * n - m * v)
    have T := OrderedRing.mul_le_mul_of_nonneg_left D t0
    have b1 := OrderedRing.mul_le_mul_of_nonneg_right (show u * (b.m : K) - (a.m : K) * v ≤ M * ((b.r : Int) : K) + N * ((a.r : Int) : K) by grind) (Std.le_of_lt P)
    have b2 := OrderedRing.mul_le_mul_of_nonneg_right (show -(M * ((b.r : Int) : K) + N * ((a.r : Int) : K)) ≤ u * (b.m : K) - (a.m : K) * v by grind) (Std.le_of_lt P)
    have e : (W - q - g) * (v * (b.m : K)) = (u * (b.m : K) - (a.m : K) * v) * Q := by grind
    have pos : 0 < v * (b.m : K) := by grind
    have a1 : W - q - g ≤ ((t' : Int) : K) := le_of_mul pos (by grind)
    have a2 : -((t' : Int) : K) ≤ W - q - g := le_of_mul pos (by grind)
    constructor <;> grind

/-! ### Minimum and maximum -/

theorem between_holds {w : K} {a b e : Int} (h1 : (a : K) ≤ w) (h2 : w ≤ (b : K)) :
    Holds (w * 2 ^ e) { m := a + b, r := (b - a).toNat, e := e - 1 } := by
  refine holds_iff.mpr ⟨w * 2, ?_, ?_, ?_⟩
  · have : (2 : K) ^ e = 2 ^ (e - 1) * 2 := by rw [← Field.zpow_add_one two_ne]; congr 1; omega
    dsimp only
    rw [this]; grind
  · have := le_cast (K := K) (show a + b - ((b - a).toNat : Int) ≤ a + a by omega)
    rw [Ring.intCast_sub, Ring.intCast_add a a] at this
    dsimp only
    grind
  · have := le_cast (K := K) (show b + b ≤ a + b + ((b - a).toNat : Int) by omega)
    rw [Ring.intCast_add b b, Ring.intCast_add (a + b)] at this
    dsimp only
    grind

/-- z is the smaller one of x and y. -/
def IsMin (x y z : K) : Prop := z ≤ x ∧ z ≤ y ∧ (z = x ∨ z = y)
def IsMax (x y z : K) : Prop := x ≤ z ∧ y ≤ z ∧ (z = x ∨ z = y)

theorem min_sound {x y z : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b) (hz : IsMin x y z)
    (r : min a b p = .ok c) : Holds z c := by
  unfold min between at r
  dsimp only at r
  generalize common a b p = e at r
  have q := zpow_pos (K := K) e
  obtain ⟨u, hu, u1, u2⟩ := holds_iff.mp (move_holds hx e)
  obtain ⟨v, hv, v1, v2⟩ := holds_iff.mp (move_holds hy e)
  rw [move_e] at hu hv
  generalize move a e = A at *
  generalize move b e = B at *
  refine round_sound ?_ r
  obtain ⟨zx, zy, hz⟩ := hz
  have lo1 := le_cast (K := K) (show Min.min (A.m - A.r) (B.m - B.r) ≤ A.m - A.r by omega)
  have lo2 := le_cast (K := K) (show Min.min (A.m - A.r) (B.m - B.r) ≤ B.m - B.r by omega)
  rw [Ring.intCast_sub] at lo1 lo2
  have hi : ∀ w : K, w ≤ u → w ≤ v → w ≤ ((Min.min (A.m + A.r) (B.m + B.r) : Int) : K) := by
    intro w w1 w2
    rcases (by omega : Min.min (A.m + A.r) (B.m + B.r) = A.m + A.r ∨ Min.min (A.m + A.r) (B.m + B.r) = B.m + B.r) with h | h
    · rw [h, Ring.intCast_add]; grind
    · rw [h, Ring.intCast_add]; grind
  rcases hz with rfl | rfl
  · rw [hu]
    have uv : u ≤ v := le_of_mul q (by rw [← hu, ← hv]; exact zy)
    exact between_holds (by grind) (hi u (Std.le_refl _) uv)
  · rw [hv]
    have vu : v ≤ u := le_of_mul q (by rw [← hu, ← hv]; exact zx)
    exact between_holds (by grind) (hi v vu (Std.le_refl _))

theorem max_sound {x y z : K} {a b c : Ball} {p : Int} (hx : Holds x a) (hy : Holds y b) (hz : IsMax x y z)
    (r : max a b p = .ok c) : Holds z c := by
  unfold max at r
  cases h : min (neg a) (neg b) p with
  | error s => rw [h] at r; cases r
  | ok d =>
    rw [h] at r
    cases r
    obtain ⟨h1, h2, h3⟩ := hz
    have m : IsMin (-x) (-y) (-z) := ⟨by grind, by grind, by grind⟩
    have := neg_sound (min_sound (neg_sound hx) (neg_sound hy) m h)
    rwa [show - -z = z by grind] at this

/-! ### Square root -/

/-- y is the root of x; 0 counts as the root of a number below 0. -/
def IsRoot (x y : K) : Prop := 0 ≤ y ∧ (y * y = x ∨ x < 0 ∧ y = 0)

theorem lt_of_sq {a b : K} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  apply Classical.byContradiction
  intro n
  have n : b ≤ a := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left n hb
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right n (show 0 ≤ a by grind)
  grind

/-- The root w of u is close to s, the root of a rounded down, if u is within t * s of a. -/
theorem root_near {w u a s t c : K} (hw : 0 ≤ w) (hu : w * w = u) (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (h1 : s * s ≤ a) (h2 : a ≤ (s + c) * (s + c)) (l : a - t * s ≤ u) (r : u ≤ a + t * s) :
    s - (t + c) ≤ w ∧ w ≤ s + (t + c) := by
  have ts := OrderedRing.mul_nonneg ht hs
  have tt := OrderedRing.mul_nonneg ht ht
  have tc := OrderedRing.mul_nonneg ht hc
  constructor
  · apply Classical.byContradiction
    intro n
    have n : w < s - (t + c) := by grind
    -- w^2 < (s - t)^2 = s^2 - t s - t (s - t)
    have k1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt n) hw
    have k2 := OrderedRing.mul_lt_mul_of_pos_right n (show 0 < s - (t + c) by grind)
    have k3 := OrderedRing.mul_nonneg ht (show 0 ≤ s - t by grind)
    have k4 := OrderedRing.mul_nonneg hc (show 0 ≤ s - (t + c) by grind)
    have k5 := OrderedRing.mul_nonneg hc (show 0 ≤ s - t by grind)
    grind
  · apply Classical.byContradiction
    intro n
    have n : s + (t + c) < w := by grind
    have k1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt n) hw
    have k2 := OrderedRing.mul_lt_mul_of_pos_right n (show 0 < w by grind)
    have k3 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt n) (show 0 ≤ s + (t + c) by grind)
    grind

theorem sqrt_sound {x y : K} {a c : Ball} {p : Int} (hx : Holds x a) (hy : IsRoot x y)
    (r : sqrt a p = .ok c) : Holds y c := by
  unfold sqrt at r
  split at r
  · cases r
  next pos =>
  dsimp only at r
  have even : a.e % 2 = 0 ∨ a.e % 2 = 1 := by omega
  generalize hk : 2 * Max.max 0 (p - len a.m.natAbs / 2 + 2) + a.e % 2 = k at r
  have k0 : 0 ≤ k := by omega
  generalize hf : (a.e - k) / 2 = f at r
  have ef : a.e = f + f + (k.toNat : Int) := by omega
  generalize k.toNat = n at *
  have F := zpow_pos (K := K) f
  have P := pow_pos (K := K) n
  have P0 := Std.le_of_lt P
  obtain ⟨u, hu, u1, u2⟩ := holds_iff.mp hx
  obtain ⟨y0, hy⟩ := hy
  -- y = w * 2^f, and w^2 = u * 2^n
  have yw : y = y / 2 ^ f * 2 ^ f := by rw [Field.div_mul_cancel]; grind
  generalize y / 2 ^ f = w at yw
  have w0 : 0 ≤ w := le_of_mul F (by rw [← yw]; grind)
  have E : (2 : K) ^ a.e = 2 ^ f * 2 ^ f * 2 ^ n := by
    rw [ef, Field.zpow_add two_ne, Field.zpow_add two_ne, Field.zpow_natCast]
  have ww : y * y = x → w * w = u * 2 ^ n := by
    intro h
    rw [yw, hu, E] at h
    have FF := OrderedRing.mul_pos F F
    have h1 : w * w * (2 ^ f * 2 ^ f) = u * 2 ^ n * (2 ^ f * 2 ^ f) := by grind
    exact Std.le_antisymm (le_of_mul FF (by grind)) (le_of_mul FF (by grind))
  split at r
  · -- the ball reaches below 0
    refine round_sound ?_ r
    rw [yw]
    refine between_holds (by rw [Ring.intCast_zero]; exact w0) ?_
    have s1 : (a.m + a.r).toNat * 2 ^ n < (Nat.sqrt ((a.m + a.r).toNat * 2 ^ n) + 1) * (Nat.sqrt ((a.m + a.r).toNat * 2 ^ n) + 1) :=
      Nat.lt_succ_sqrt _
    generalize Nat.sqrt ((a.m + a.r).toNat * 2 ^ n) + 1 = s at *
    have s1 := lt_cast (K := K) (Int.ofNat_lt.mpr s1)
    have s0 : (0 : K) ≤ ((s : Int) : K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.natCast_pow, Int.cast_ofNat_Int, Ring.intCast_mul,
      Ring.intCast_mul, cast_pow, Ring.intCast_add] at s1
    rcases hy with h | h
    · have h := ww h
      have := OrderedRing.mul_le_mul_of_nonneg_right u2 P0
      exact Std.le_of_lt (lt_of_sq s0 (by grind))
    · have : w = 0 := by
        have z := h.2; rw [yw] at z
        rcases Field.of_mul_eq_zero z with z | z <;> grind
      rw [this]; exact s0
  next low =>
  have low := le_cast (K := K) (show (a.r : Int) ≤ a.m by omega)
  have x0 : 0 ≤ x := by rw [hu]; exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (zpow_pos a.e))
  have hy : y * y = x := by rcases hy with h | h <;> grind
  split at r
  · next z =>
    cases r
    have r0 : a.r = 0 := by omega
    have u0 : u = 0 := by
      rw [z, r0, Int.natCast_zero, Ring.intCast_zero] at u1 u2; grind
    have : y = 0 := by
      rw [hu, u0, Semiring.zero_mul] at hy
      rcases Field.of_mul_eq_zero hy with h | h <;> exact h
    rw [this]
    refine holds_iff.mpr ⟨0, ?_, ?_⟩
    · rw [Semiring.zero_mul]
    · simp only [Int.natCast_zero, Ring.intCast_zero]; grind
  next nz =>
  refine round_sound ?_ r
  refine holds_iff.mpr ⟨w, yw, ?_⟩
  have ww := ww hy
  have q1 : 0 < 2 ^ n := Nat.two_pow_pos n
  have a0 : 0 < a.m.toNat * 2 ^ n := Nat.mul_pos (by omega) q1
  have s1 : Nat.sqrt (a.m.toNat * 2 ^ n) * Nat.sqrt (a.m.toNat * 2 ^ n) ≤ a.m.toNat * 2 ^ n := Nat.sqrt_le _
  have s2 : a.m.toNat * 2 ^ n < (Nat.sqrt (a.m.toNat * 2 ^ n) + 1) * (Nat.sqrt (a.m.toNat * 2 ^ n) + 1) := Nat.lt_succ_sqrt _
  have cA : (((a.m.toNat * 2 ^ n : Nat) : Int) : K) = (a.m : K) * 2 ^ n := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.natCast_pow, Int.cast_ofNat_Int, Ring.intCast_mul, cast_pow]
  generalize a.m.toNat * 2 ^ n = A at *
  generalize Nat.sqrt A = s at *
  have sp : 0 < s := by
    rcases Nat.eq_zero_or_pos s with z | z
    · subst z; omega
    · exact z
  have t1 : a.r * 2 ^ n ≤ (a.r * 2 ^ n + s - 1) / s * s := by
    have e := Nat.div_add_mod (a.r * 2 ^ n + s - 1) s
    have l := Nat.mod_lt (a.r * 2 ^ n + s - 1) sp
    rw [Nat.mul_comm] at e
    omega
  generalize (a.r * 2 ^ n + s - 1) / s = t at *
  have s3 : A ≤ (s + if s * s = A then 0 else 1) * (s + if s * s = A then 0 else 1) := by
    split
    · next h => simp only [Nat.add_zero]; omega
    · omega
  generalize (if s * s = A then 0 else 1 : Nat) = c' at *
  have t1 := le_cast (K := K) (Int.ofNat_le.mpr t1)
  have s1 := le_cast (K := K) (Int.ofNat_le.mpr s1)
  have s3 := le_cast (K := K) (Int.ofNat_le.mpr s3)
  have c0 : ∀ i : Nat, (0 : K) ≤ ((i : Int) : K) := fun i => OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right u1 P0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right u2 P0
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Ring.intCast_add, Ring.intCast_mul, cast_pow] at *
  exact root_near w0 ww (c0 s) (c0 t) (c0 c') s1 s3 (by grind) (by grind)

/-! ### Comparisons -/

/-- The sign of a number from its ball. -/
theorem neg_of {x : K} {b : Ball} (h : Holds x b) (n : b.m + b.r < 0) : x < 0 := by
  obtain ⟨u, rfl, _, h2⟩ := holds_iff.mp h
  have n := lt_cast (K := K) n
  rw [Ring.intCast_add, Ring.intCast_zero] at n
  have := OrderedRing.mul_pos (show 0 < -u by grind) (zpow_pos (K := K) b.e)
  grind

theorem nonneg_of {x : K} {b : Ball} (h : Holds x b) (n : (b.r : Int) ≤ b.m) : 0 ≤ x := by
  obtain ⟨u, rfl, h1, _⟩ := holds_iff.mp h
  have n := le_cast (K := K) n
  exact OrderedRing.mul_nonneg (show 0 ≤ u by grind) (Std.le_of_lt (zpow_pos (K := K) b.e))

theorem pos_of {x : K} {b : Ball} (h : Holds x b) (n : 0 < b.m - b.r) : 0 < x := by
  obtain ⟨u, rfl, h1, _⟩ := holds_iff.mp h
  have n := lt_cast (K := K) n
  rw [Ring.intCast_sub, Ring.intCast_zero] at n
  exact OrderedRing.mul_pos (show 0 < u by grind) (zpow_pos (K := K) b.e)

theorem below_sound {x y : K} {a b : Ball} {p : Int} {t : Bool} (hx : Holds x a) (hy : Holds y b)
    (r : below a b p = .ok t) : if t then x < y else y ≤ x := by
  unfold below at r
  cases h : sub a b p with
  | error s => rw [h] at r; cases r
  | ok d =>
    have s := sub_sound hx hy h
    rw [h] at r
    simp only [bind, Except.bind] at r
    split at r
    · next n => cases r; have := neg_of s n; simp only [ite_true]; grind
    · split at r
      · next n => cases r; have := nonneg_of s n; simp only [Bool.false_eq_true, ite_false]; grind
      · cases r

theorem rtest_sound {a b x : K} {A B X : Ball} {p : Int} {S : Side → Prop} (ha : Holds a A) (hb : Holds b B)
    (hx : Holds x X) (r : rtest A B X p = .ok S) : (S .left → x < b) ∧ (S .right → a < x) ∧ (S .left ∨ S .right) := by
  unfold rtest at r
  cases h1 : sub X B p with
  | error s => rw [h1] at r; cases r
  | ok u =>
    cases h2 : sub X A p with
    | error s => rw [h1, h2] at r; cases r
    | ok v =>
      have s1 := sub_sound hx hb h1
      have s2 := sub_sound hx ha h2
      rw [h1, h2] at r
      simp only [bind, Except.bind] at r
      split at r
      · cases r
      · next n =>
        cases r
        refine ⟨fun l => ?_, fun l => ?_, ?_⟩
        · have := neg_of s1 l; grind
        · have := pos_of s2 l; grind
        · show u.m + u.r < 0 ∨ 0 < v.m - v.r
          omega

/-! ### Expressions -/

theorem lit_sound (n : Int) : Holds (n : K) (lit n) := by
  unfold Holds lit
  simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero, Field.zpow_zero, Semiring.mul_one]
  exact ⟨Std.le_refl _, Std.le_refl _⟩

/-- An expression; a variable stands for a number computed before. -/
inductive Expr where
  | var (i : Nat)
  | lit (n : Int)
  | neg (s : Expr)
  | add (s t : Expr)
  | sub (s t : Expr)
  | mul (s t : Expr)
  | div (s t : Expr)
  | abs (s : Expr)
  | min (s t : Expr)
  | max (s t : Expr)
  | sqrt (s : Expr)

open Classical in
/-- What it means. Not every field has roots; `root` is where they come from. -/
noncomputable def Expr.value (root : K → K) (ρ : Nat → K) : Expr → K
  | .var i => ρ i
  | .lit n => (n : K)
  | .neg s => -s.value root ρ
  | .add s t => s.value root ρ + t.value root ρ
  | .sub s t => s.value root ρ - t.value root ρ
  | .mul s t => s.value root ρ * t.value root ρ
  | .div s t => s.value root ρ / t.value root ρ
  | .abs s => if 0 ≤ s.value root ρ then s.value root ρ else -s.value root ρ
  | .min s t => if s.value root ρ ≤ t.value root ρ then s.value root ρ else t.value root ρ
  | .max s t => if s.value root ρ ≤ t.value root ρ then t.value root ρ else s.value root ρ
  | .sqrt s => root (s.value root ρ)

/-- `root` gives a root wherever the expression asks for one. In the real numbers it always can. -/
def Expr.Rooted (root : K → K) (ρ : Nat → K) : Expr → Prop
  | .var _ | .lit _ => True
  | .neg s | .abs s => s.Rooted root ρ
  | .add s t | .sub s t | .mul s t | .div s t | .min s t | .max s t => s.Rooted root ρ ∧ t.Rooted root ρ
  | .sqrt s => s.Rooted root ρ ∧ IsRoot (s.value root ρ) (root (s.value root ρ))

theorem rooted {root : K → K} (h : ∀ x, IsRoot x (root x)) (ρ : Nat → K) (t : Expr) : t.Rooted root ρ := by
  induction t <;> simp_all [Expr.Rooted]

/-- No divisor is 0. -/
def Expr.Defined (root : K → K) (ρ : Nat → K) : Expr → Prop
  | .var _ | .lit _ => True
  | .neg s | .abs s | .sqrt s => s.Defined root ρ
  | .add s t | .sub s t | .mul s t | .min s t | .max s t => s.Defined root ρ ∧ t.Defined root ρ
  | .div s t => s.Defined root ρ ∧ t.Defined root ρ ∧ t.value root ρ ≠ 0

/-- What a run with p bits computes. -/
def Expr.eval (β : Nat → Ball) (p : Int) : Expr → Result Ball
  | .var i => .ok (β i)
  | .lit n => .ok (Ball.lit n)
  | .neg s => do let a ← s.eval β p; .ok (Ball.neg a)
  | .add s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.add a b p
  | .sub s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.sub a b p
  | .mul s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.mul a b p
  | .div s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.div a b p
  | .abs s => do let a ← s.eval β p; .ok (Ball.abs a)
  | .min s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.min a b p
  | .max s t => do let a ← s.eval β p; let b ← t.eval β p; Ball.max a b p
  | .sqrt s => do let a ← s.eval β p; Ball.sqrt a p

theorem bind_ok {α β : Type} {r : Result α} {f : α → Result β} {c : β} (h : r >>= f = .ok c) :
    ∃ a, r = .ok a ∧ f a = .ok c := by
  cases r with
  | error s => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A run that ends has divided by no 0, and its ball holds the value. -/
theorem eval_sound {root : K → K} {ρ : Nat → K} {β : Nat → Ball} {p : Int} (hv : ∀ i, Holds (ρ i) (β i)) (t : Expr) (hr : t.Rooted root ρ) {c : Ball}
    (h : t.eval β p = .ok c) : t.Defined root ρ ∧ Holds (t.value root ρ) c := by
  induction t generalizing c with
  | var i => cases h; exact ⟨trivial, hv i⟩
  | lit n => cases h; exact ⟨trivial, lit_sound n⟩
  | neg s ih =>
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases h
    exact ⟨(ih hr ha).1, neg_sound (ih hr ha).2⟩
  | add s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    exact ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1⟩, add_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 h⟩
  | sub s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    exact ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1⟩, sub_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 h⟩
  | mul s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    exact ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1⟩, mul_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 h⟩
  | div s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    have d := div_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 h
    exact ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1, d.1⟩, d.2⟩
  | abs s ih =>
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases h
    refine ⟨(ih hr ha).1, abs_sound (ih hr ha).2 ?_ ?_⟩ <;> simp only [Expr.value] <;> split <;> grind
  | min s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    refine ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1⟩, min_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 ?_ h⟩
    simp only [Expr.value, IsMin]; split <;> grind
  | max s t ih1 ih2 =>
    obtain ⟨a, ha, h⟩ := bind_ok h; obtain ⟨b, hb, h⟩ := bind_ok h
    refine ⟨⟨(ih1 hr.1 ha).1, (ih2 hr.2 hb).1⟩, max_sound (ih1 hr.1 ha).2 (ih2 hr.2 hb).2 ?_ h⟩
    simp only [Expr.value, IsMax]; split <;> grind
  | sqrt s ih =>
    obtain ⟨a, ha, h⟩ := bind_ok h
    exact ⟨(ih hr.1 ha).1, sqrt_sound (ih hr.1 ha).2 hr.2 h⟩

end

/-- The rationals are such a field, so the theorems do not speak of nothing: here without roots, or with one that is rational. -/
example {p : Int} (t : Expr) (hr : t.Rooted id fun _ => (0 : Rat)) {c : Ball} (h : t.eval (fun _ => lit 0) p = .ok c) :
    Holds (t.value id fun _ => (0 : Rat)) c :=
  (eval_sound (fun _ => by have := lit_sound (K := Rat) 0; rwa [Ring.intCast_zero] at this) t hr h).2
example {p : Int} {c : Ball} (h : sqrt (lit 4) p = .ok c) : Holds (2 : Rat) c :=
  sqrt_sound (lit_sound 4) ⟨by decide, .inl (by rw [Ring.intCast_ofNat]; grind)⟩ h

end Edoxa.Ball
