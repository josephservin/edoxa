/-
`exp` of `precise` for up to 4,500 bits (edoxac/runtime/fixed.h), and `exp` for all.

The steps are those of QuickExp256.lean with W = 64 n bits behind the point: x = k log 2 + t, t = i/32 + j/1024 + l/32768 + u with u < 2^-15. New is the
series: its length depends on n, and it is computed in groups of m terms, with the powers of u up to the m-th (`sumLoop`).

* `loop_near`      the loop gives the sum, wrong by at most 20 units for any number of terms: each step divides the error of those before
* `partF_near`     e^t
* `middleF_near`   e^x for the middle of a ball
* `exp_sound`      **if x is in the ball a, and `exp` of a gives a ball, then e^x is in it**
* `loop_fits`      no number of the loop is longer than the n + 1 limbs it has in the runtime

FixedTables.lean has the tables, `check.sh` compares them with those of the runtime, and `Compare.lean` the balls.
-/
import EdoxaProofs.FixedTables
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 6000

/-! ### The model -/

/-- y^i, for a number y with W bits behind the point; each product is cut off. -/
def power (W y : Nat) : Nat → Nat
  | 0 => 2 ^ W
  | i + 1 => power W y i * y / 2 ^ W

/-- What is multiplied by y^(m j) later, y < 2^-q, keeps only its multiples of this. -/
def lowFor (n q m j : Nat) : Nat := 2 ^ (64 * Min.min (n - 2) (j * m * q / 64))

/-- The k-th term is added to a, the terms after it. -/
def withTerm (n q m y : Nat) (s : Int) (k : Nat) (a : Int) (c : Nat) : Int :=
  let L := lowFor n q m (k / m)
  a + s ^ k * ((c : Int) * ((power (64 * n) y (k % m) / L * L : Nat) : Int))

/-- c takes up the factor g, or a is divided by c if g does not fit into it any more. -/
def divided (L : Nat) (g : Nat) (a : Int) (c : Nat) : Int × Nat :=
  if 2 ^ 62 ≤ c * g then (a.tdiv (L * c : Nat) * L, g) else (a, c * g)

/-- a times p, both cut to multiples of K. -/
def timesPower (W K p : Nat) (a : Int) : Int := (a.tdiv K * (p / K : Nat)).tdiv (2 ^ W / K : Nat) * K

/-- The terms k, ..., 0 are added to a / c, the sum of those after them. s is 1, or -1 for alternating signs. -/
def sumLoop (f : Nat → Nat) (s : Int) (n q m y : Nat) : Nat → Int → Nat → Int
  | 0, a, c => (withTerm n q m y s 0 a c).tdiv c
  | k + 1, a, c =>
    let d := divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c
    sumLoop f s n q m y k (if (k + 1) % m = 0 then timesPower (64 * n) (lowFor n q m (k / m)) (power (64 * n) y m) d.1 else d.1) d.2

/-- m, about the root of N -/
def groups (N : Nat) (m : Nat := 2) : Nat := if m * m < N ∧ m < 19 then groups N (m + 1) else m
termination_by 19 - m

/-- e^t 2^(64 n - 3) for t = T / 2^(64 n). -/
def expPartF (n T : Nat) : Nat :=
  let W := 64 * n
  let N := terms (fun k => k) 15 W 1 0
  let a := sumLoop (fun k => k) 1 n 15 (groups N) (T % 2 ^ (W - 15)) (N - 1) 0 1
  let cut := fun A : Nat => A / 2 ^ (4608 - W)
  let e := cut (fixed32.getD (T / 2 ^ (W - 5)) 0) * cut (fixed1024.getD (T / 2 ^ (W - 10) % 32) 0) / 2 ^ W * cut (fixed32768.getD (T / 2 ^ (W - 15) % 32) 0) / 2 ^ W
  a.toNat * e / 2 ^ W

/-- The rest t and the exponent k of the number V / 2^(64 n), or of its negative. -/
def reducedF (n V : Nat) (neg : Bool) : Option (Nat × Int) :=
  let W := 64 * n
  let L := logTwoFixed / 2 ^ (4608 - W)
  let k := V / 2 ^ (W - 40) * 0xb8aa3b295c17f0bb / 2 ^ 103
  let H := k * L / 2 ^ 64
  if H ≤ V ∧ V - H < 2 ^ W then
    if neg then if V - H ≤ L / 2 ^ 64 then some (L / 2 ^ 64 - (V - H), -(k : Int) - 1) else none
    else some (V - H, k)
  else none

def limbsFor (p : Int) : Nat := Max.max 4 ((p + 87).toNat / 64)

/-- e^x for the middle of the ball, if it is for this. -/
def middleF (x : Ball) (p : Int) : Option Ball :=
  if 4 ≤ p ∧ p ≤ 4500 ∧ x.m ≠ 0 ∧ -2 ^ 40 ≤ x.e ∧ len x.m.natAbs + x.e ≤ 20 then
    let n := limbsFor p
    match reducedF n (shift x.m.natAbs (x.e + (64 * n : Nat))) (x.m < 0) with
    | some (t, k) => if t < 23 * 2 ^ (64 * n - 5) then some { m := expPartF n t, r := 64, e := k + 3 - (64 * n : Nat) } else none
    | none => none
  else none

/-- With 128 bits, or else with 256, or else with as many as it takes. -/
def anyMiddle (x : Ball) (p : Int) : Option Ball := match quickMiddle x p with
  | some z => some z
  | none => match middle256 x p with
    | some z => some z
    | none => middleF x p

/-- `exp`. -/
def exp (x : Ball) (p : Int) : Result Ball :=
  match anyMiddle x p with
  | some z => if 0 < len x.r + x.e then .error .tooFew else do
    let z ← round z (p + 8)
    let c ← expRest x p
    mul z c p
  | none => expLong x p

/-! ### The loop -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- a is b, but for an error e -/
abbrev Near (a b e : K) : Prop := -e ≤ a - b ∧ a - b ≤ e

theorem near_mul {a b e c d : K} (n : Near a b e) (l : -d ≤ c) (r : c ≤ d) : Near (a * c) (b * c) (e * d) := by
  have := mul_bound n.1 n.2 l r
  unfold Near; constructor <;> grind
theorem near_scale {a b e c : K} (n : Near a b e) (l : 0 ≤ c) : Near (c * a) (c * b) (c * e) := by
  have := near_mul n (c := c) (d := c) (by grind) (Std.IsPreorder.le_refl _)
  unfold Near at *; constructor <;> grind

theorem tdivided_near (a : Int) {d : Nat} (hd : 0 < d) : Near (((a.tdiv d : Int) : K) * ((d : Int) : K)) (a : K) ((d : Int) : K) := by
  have e := Int.mul_tdiv_add_tmod a d
  have l := Int.tmod_lt_of_pos a (show (0 : Int) < d by omega)
  have g := Int.lt_tmod_of_pos a (show (0 : Int) < d by omega)
  have e : ((d * a.tdiv d + a.tmod d : Int) : K) = (a : K) := congrArg (fun i : Int => (i : K)) e
  rw [Ring.intCast_add, Ring.intCast_mul] at e
  have l := le_cast (K := K) (Int.le_of_lt l)
  have g := le_cast (K := K) (show -(d : Int) ≤ a.tmod d by omega)
  rw [Ring.intCast_neg] at g
  unfold Near; constructor <;> grind

theorem power_near {W : Nat} {h : K} (u : Unit W h) {y : Nat} (y1 : val h y ≤ 1 / 32) (i : Nat) :
    0 ≤ val h (power W y i) ∧ val h (power W y i) ≤ val h y ^ i ∧ val h y ^ i ≤ val h (power W y i) + 17 / 16 * h ∧ val h y ^ i ≤ 1 := by
  have y0 := val_nonneg u y
  have hp := u.pos
  induction i with
  | zero =>
    unfold power
    rw [val_all u, Semiring.pow_zero]
    refine ⟨by grind, by grind, by grind, by grind⟩
  | succ i ih =>
    obtain ⟨a, b, c, d⟩ := ih
    unfold power
    have p := Nat.two_pow_pos W
    have q := prod_near u (A := power W y i) (B := y) (H := power W y i * y / 2 ^ W) (c := 1) (Nat.div_mul_le_self _ _)
      (by have := Nat.lt_div_mul_add (a := power W y i * y) p; rw [Nat.add_mul]; omega)
    rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one] at q
    refine ⟨val_nonneg u _, ?_⟩
    rw [Semiring.pow_succ]
    generalize val h (power W y i * y / 2 ^ W) = z at *
    generalize val h (power W y i) = P at *
    generalize val h y = x at *
    generalize x ^ i = X at *
    have m1 := OrderedRing.mul_le_mul_of_nonneg_right b y0
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right c y0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left y1 (Std.le_of_lt hp)
    have m4 := OrderedRing.mul_le_mul_of_nonneg_right d y0
    refine ⟨by grind, by grind, by grind⟩

/-- The same after the lower part is left out -/
theorem power_cut {W : Nat} {h : K} (u : Unit W h) {y : Nat} (y1 : val h y ≤ 1 / 32) (i : Nat) {L : Nat} (hL : 0 < L) {U : K} (lu : val h L ≤ U) :
    0 ≤ val h (power W y i / L * L) ∧ val h (power W y i / L * L) ≤ val h y ^ i ∧ Near (val h (power W y i / L * L)) (val h y ^ i) (33 / 16 * U) := by
  obtain ⟨a, b, c, d⟩ := power_near u y1 i
  have e := val_mono u (Nat.div_mul_le_self (power W y i) L)
  have f := val_mono u (Nat.le_of_lt (Nat.lt_div_mul_add (a := power W y i) hL))
  have g := val_mono u (show 1 ≤ L from hL)
  rw [val_add] at f
  rw [val_one] at g
  refine ⟨val_nonneg u _, by grind, ?_⟩
  unfold Near; constructor <;> grind

/-- X/f(k+1) + X^2/(f(k+1) f(k+2)) + ..., r terms -/
def rest (f : Nat → Nat) (X : K) : Nat → Nat → K
  | _, 0 => 0
  | k, r + 1 => X / ((f (k + 1) : Int) : K) * (1 + rest f X (k + 1) r)

theorem rest_sum (f : Nat → Nat) (X : K) (r : Nat) : ∀ k, rest f X k r = sum (fun j => X / ((f j : Int) : K)) k r := by
  induction r with
  | zero => intro k; rfl
  | succ r ih =>
    intro k
    rw [Nat.add_comm r 1, sum_add, Nat.add_comm 1 r]
    simp only [rest, sum, prod, Nat.add_zero]
    rw [ih]; grind

theorem div_small {X : K} (l : -(1 / 2) ≤ X) (r : X ≤ 1 / 2) {g : Nat} (hg : 1 ≤ g) : -(1 / 2) ≤ X / ((g : Int) : K) ∧ X / ((g : Int) : K) ≤ 1 / 2 := by
  have c := le_cast (K := K) (show (1 : Int) ≤ g by omega)
  rw [Ring.intCast_one] at c
  have i := inv_le c
  have := mul_bound l r (show -1 ≤ 1 / ((g : Int) : K) by grind) i.2
  constructor <;> grind

theorem rest_small {f : Nat → Nat} (hf : ∀ j, 1 ≤ j → 1 ≤ f j) {X : K} (l : -(1 / 2) ≤ X) (u : X ≤ 1 / 2) (r : Nat) : ∀ k, -1 ≤ rest f X k r ∧ rest f X k r ≤ 1 := by
  induction r with
  | zero => intro k; unfold rest; constructor <;> grind
  | succ r ih =>
    intro k
    have a := ih (k + 1)
    have b := div_small l u (hf (k + 1) (by omega))
    have := mul_bound b.1 b.2 (show -2 ≤ 1 + rest f X (k + 1) r by grind) (show 1 + rest f X (k + 1) r ≤ 2 by grind)
    unfold rest; constructor <;> grind

/-- The k-th term: S = +-1 its sign -/
theorem term_near {a p h c S x R B U : K} (hS : S = 1 ∨ S = -1) (c0 : 0 ≤ c) (na : Near (a * h) (c * (S * x * R)) (c * (B * U)))
    (np : Near (p * h) x (33 / 16 * U)) : Near ((a + S * (c * p)) * h) (c * (S * x * (1 + R))) (c * ((B + 33 / 16) * U)) := by
  have m := near_scale np c0
  unfold Near at *
  rcases hS with rfl | rfl <;> constructor <;> grind

theorem mul_over {G T : K} (p : 0 < G) : G * (T / G) = T := by
  have : T / G * G = T := by rw [Field.div_mul_cancel]; grind
  grind

theorem divided_near {L g c : Nat} (hL : 0 < L) (hg : 1 ≤ g) (hc : 1 ≤ c) {a : Int} {h T A U : K} (h0 : 0 < h) (lu : val h L ≤ U) (A0 : 0 ≤ A)
    (na : Near ((a : K) * h) (((c : Int) : K) * T) (((c : Int) : K) * (A * U))) :
    let d := divided L g a c
    1 ≤ d.2 ∧ Near ((d.1 : K) * h) (((d.2 : Int) : K) * (T / ((g : Int) : K))) (((d.2 : Int) : K) * ((A / ((g : Int) : K) + 1) * U)) := by
  have g1 := le_cast (K := K) (show (1 : Int) ≤ g by omega)
  have c1 := le_cast (K := K) (show (1 : Int) ≤ c by omega)
  rw [Ring.intCast_one] at g1 c1
  have gp : 0 < ((g : Int) : K) := by grind
  have U0 : 0 ≤ U := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) (show (0 : Int) ≤ L by omega)) (Std.le_of_lt h0)
    unfold val at lu; rw [Ring.intCast_zero] at this; grind
  have AU := OrderedRing.mul_nonneg A0 U0
  dsimp only
  unfold divided
  split
  · refine ⟨hg, ?_⟩
    have t := tdivided_near (K := K) a (d := L * c) (Nat.mul_pos hL (by omega))
    dsimp only
    rw [Ring.intCast_mul]
    generalize ((a.tdiv (L * c : Nat) : Int) : K) = q at *
    rw [Int.natCast_mul, Ring.intCast_mul] at t
    unfold val at lu
    generalize ((L : Int) : K) = l at *
    generalize ((c : Int) : K) = C at *
    generalize ((g : Int) : K) = G at *
    generalize (a : K) = α at *
    have t1 := OrderedRing.mul_le_mul_of_nonneg_right t.1 (Std.le_of_lt h0)
    have t2 := OrderedRing.mul_le_mul_of_nonneg_right t.2 (Std.le_of_lt h0)
    have cp : 0 < C := by grind
    have m := OrderedRing.mul_le_mul_of_nonneg_left lu (Std.le_of_lt cp)
    have gu := OrderedRing.mul_le_mul_of_nonneg_right g1 U0
    have e1 : G * (T / G) = T := mul_over gp
    have e2 : G * ((A / G + 1) * U) = A * U + G * U := by
      have : G * (A / G) = A := mul_over gp
      grind
    rw [e1, e2]
    have m2 := OrderedRing.mul_le_mul_of_nonneg_left gu (Std.le_of_lt cp)
    clear gu lu AU
    unfold Near at *
    constructor <;> apply le_of_mul cp <;> grind
  · refine ⟨Nat.mul_pos hc hg, ?_⟩
    dsimp only
    rw [Int.natCast_mul, Ring.intCast_mul]
    generalize ((c : Int) : K) = C at *
    generalize ((g : Int) : K) = G at *
    have e1 : C * G * (T / G) = C * T := by
      have : G * (T / G) = T := mul_over gp
      grind
    have e2 : C * G * ((A / G + 1) * U) = C * (A * U) + C * (G * U) := by
      have : G * (A / G) = A := mul_over gp
      grind
    rw [e1, e2]
    have := OrderedRing.mul_nonneg (show 0 ≤ C by grind) (OrderedRing.mul_nonneg (Std.le_of_lt gp) U0)
    unfold Near at *
    constructor <;> grind

theorem timesPower_near {W l p c : Nat} (hl : l ≤ W) {a : Int} {h T E U V X : K} (u : Unit W h) (hc : 1 ≤ c)
    (na : Near ((a : K) * h) (((c : Int) : K) * T) (((c : Int) : K) * (E * V))) (T1 : -1 ≤ T) (T2 : T ≤ 1) (E0 : 0 ≤ E) (V0 : 0 ≤ V)
    (X1 : X ≤ 1) (hV : V * X ≤ U) (lu : val h (2 ^ l) ≤ U)
    (np : 0 ≤ val h (p / 2 ^ l * 2 ^ l) ∧ val h (p / 2 ^ l * 2 ^ l) ≤ X ∧ Near (val h (p / 2 ^ l * 2 ^ l)) X (33 / 16 * U)) :
    Near ((timesPower W (2 ^ l) p a : K) * h) (((c : Int) : K) * (T * X)) (((c : Int) : K) * ((E + 65 / 16) * U)) := by
  have pl := Nat.two_pow_pos l
  have dv : 2 ^ W / 2 ^ l = 2 ^ (W - l) := Nat.pow_div hl (by decide)
  have dp := Nat.two_pow_pos (W - l)
  have hp := u.pos
  have o := u.one
  unfold timesPower
  rw [dv]
  have t1 := tdivided_near (K := K) a pl
  have t2 := tdivided_near (K := K) (a.tdiv (2 ^ l : Nat) * (p / 2 ^ l : Nat)) dp
  rw [Ring.intCast_mul] at t2 ⊢
  have hh : ((((2 ^ (W - l) : Nat)) : Int) : K) * (((2 ^ l : Nat) : Int) : K) * h = 1 := by
    rw [cast_nat_pow, cast_nat_pow, ← Semiring.pow_add, show W - l + l = W by omega]; exact o
  have c1 := le_cast (K := K) (show (1 : Int) ≤ c by omega)
  rw [Ring.intCast_one] at c1
  have L0 := val_nonneg u (2 ^ l)
  unfold val at np lu L0
  rw [Int.natCast_mul, Ring.intCast_mul] at np
  generalize (((a.tdiv (2 ^ l : Nat) * (p / 2 ^ l : Nat)).tdiv (2 ^ (W - l) : Nat) : Int) : K) = t at *
  generalize ((a.tdiv (2 ^ l : Nat) : Int) : K) = A at *
  generalize (((p / 2 ^ l : Nat) : Int) : K) = P at *
  generalize (((2 ^ l : Nat) : Int) : K) = L at *
  generalize (((2 ^ (W - l) : Nat) : Int) : K) = D at *
  generalize ((c : Int) : K) = C at *
  generalize (a : K) = α at *
  clear dv dp pl hl o
  obtain ⟨p0, p1, p2⟩ := np
  -- t L h is A L h times P L h, but for L h
  have s : Near (t * L * h) ((A * L * h) * (P * L * h)) (L * h) := by
    have Lh := near_mul t2 (c := L * h * (L * h)) (d := L * h * (L * h)) (by have := OrderedRing.mul_nonneg L0 L0; grind) (Std.IsPreorder.le_refl _)
    have e1 : t * D * (L * h * (L * h)) = t * L * h := by
      rw [show t * D * (L * h * (L * h)) = t * L * h * (D * L * h) by grind, hh]; grind
    have e2 : D * (L * h * (L * h)) = L * h := by
      rw [show D * (L * h * (L * h)) = L * h * (D * L * h) by grind, hh]; grind
    rw [e1, e2] at Lh
    rwa [show A * P * (L * h * (L * h)) = (A * L * h) * (P * L * h) by grind] at Lh
  have a1 : Near (A * L * h) (C * T) (C * (E * V) + L * h) := by
    have := near_mul t1 (c := h) (d := h) (by grind) (Std.IsPreorder.le_refl _)
    unfold Near at *; constructor <;> grind
  have CEV := OrderedRing.mul_nonneg (show 0 ≤ C by grind) (OrderedRing.mul_nonneg E0 V0)
  generalize P * L * h = π at *
  generalize A * L * h = β at *
  generalize t * L * h = τ at *
  have b1 := mul_bound (B := X) a1.1 a1.2 (show -X ≤ π by grind) p1
  have b2 := mul_bound p2.1 p2.2 T1 T2
  have b3 := near_scale (a := π * T) (b := X * T) (e := 33 / 16 * U) (c := C) (by unfold Near; constructor <;> grind) (by grind)
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left hV (OrderedRing.mul_nonneg (show 0 ≤ C by grind) E0)
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left X1 L0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right c1 (show 0 ≤ U by grind)
  unfold Near at *
  clear b2 t1 t2 na a1 hh CEV
  constructor <;> grind

theorem sign_pow {S : K} (hS : S = 1 ∨ S = -1) (k : Nat) : (S ^ k = 1 ∨ S ^ k = -1) ∧ S ^ (k + 1) = S ^ k * S := by
  refine ⟨?_, Semiring.pow_succ _ _⟩
  induction k with
  | zero => left; exact Semiring.pow_zero _
  | succ k ih => rw [Semiring.pow_succ]; rcases ih with a | a <;> rcases hS with b | b <;> rw [a, b] <;> grind

/-- What the errors are measured by: in the j-th group a unit h may be so much larger -/
def groupUnit (h : K) (q m j : Nat) : K := 2 ^ (j * m * q) * h

theorem low_le {n q m j : Nat} {h : K} (h0 : 0 < h) : val h (lowFor n q m j) ≤ groupUnit h q m j := by
  unfold val lowFor groupUnit
  rw [cast_nat_pow]
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (Std.le_of_lt h0)
  rw [← Field.zpow_natCast, ← Field.zpow_natCast]
  apply zpow_mono
  have : 64 * Min.min (n - 2) (j * m * q / 64) ≤ j * m * q := by omega
  exact_mod_cast this

theorem scale_down {q m j : Nat} {h x : K} (h0 : 0 < h) (x0 : 0 ≤ x) (xq : x * 2 ^ q ≤ 1) : groupUnit h q m (j + 1) * x ^ m ≤ groupUnit h q m j := by
  unfold groupUnit
  have p : ∀ i : Nat, 0 ≤ x ^ i * 2 ^ (i * q) ∧ x ^ i * 2 ^ (i * q) ≤ 1 := by
    intro i
    induction i with
    | zero => rw [Nat.zero_mul, Semiring.pow_zero, Semiring.pow_zero]; constructor <;> grind
    | succ i ih =>
      have e : x ^ (i + 1) * 2 ^ ((i + 1) * q) = x ^ i * 2 ^ (i * q) * (x * 2 ^ q) := by
        rw [Nat.succ_mul, Semiring.pow_add, Semiring.pow_succ]; grind
      have y0 := OrderedRing.mul_nonneg x0 (Std.le_of_lt (pow_pos (K := K) q))
      have := OrderedRing.mul_le_mul_of_nonneg_left xq ih.1
      have := OrderedRing.mul_nonneg ih.1 y0
      rw [e]; constructor <;> grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (p m).2 (OrderedRing.mul_nonneg (Std.le_of_lt (pow_pos (K := K) (j * m * q))) (Std.le_of_lt h0))
  rw [show (j + 1) * m * q = j * m * q + m * q by rw [Nat.succ_mul, Nat.add_mul], Semiring.pow_add]
  grind

/-- The errors so far, in units of the group -/
def errors (k : Nat) : K := if k = 0 then 17 else 13

/-- The state of the loop before the k-th term is added: the sum of the r terms after it -/
def LoopState (f : Nat → Nat) (S x h : K) (q m : Nat) (k r : Nat) (a : Int) (c : Nat) : Prop :=
  1 ≤ c ∧ Near ((a : K) * h) (((c : Int) : K) * (S ^ k * x ^ (k % m) * rest f (S * x) k r)) (((c : Int) : K) * (errors k * groupUnit h q m (k / m)))

/-- What one turn of the loop needs -/
structure LoopGood (f : Nat → Nat) (s : Int) (n q m y : Nat) (h : K) : Prop where
  unit : Unit (64 * n) h
  small : val h y ≤ 1 / 32
  under : val h y * 2 ^ q ≤ 1
  sign : (s : K) = 1 ∨ (s : K) = -1
  one : f 1 ≥ 1
  two : ∀ j, 2 ≤ j → 2 ≤ f j
  group : 2 ≤ m

theorem LoopGood.pos {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) : ∀ j, 1 ≤ j → 1 ≤ f j := by
  intro j hj
  by_cases e : j = 1
  · subst e; exact g.one
  · have := g.two j (by omega); omega

theorem LoopGood.ratio {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) : -(1 / 2) ≤ (s : K) * val h y ∧ (s : K) * val h y ≤ 1 / 2 := by
  have a := val_nonneg g.unit y
  have b := g.small
  rcases g.sign with e | e <;> rw [e] <;> constructor <;> grind

theorem scale_pos {h : K} (h0 : 0 < h) (q m j : Nat) : 0 ≤ groupUnit h q m j :=
  OrderedRing.mul_nonneg (Std.le_of_lt (pow_pos (K := K) _)) (Std.le_of_lt h0)

/-- With the k-th term -/
theorem withTerm_near {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) {k r : Nat} {a : Int} {c : Nat}
    (st : LoopState f (s : K) (val h y) h q m k r a c) :
    Near ((withTerm n q m y s k a c : K) * h) (((c : Int) : K) * ((s : K) ^ k * val h y ^ (k % m) * (1 + rest f ((s : K) * val h y) k r)))
      (((c : Int) : K) * ((errors k + 33 / 16) * groupUnit h q m (k / m))) := by
  have l := low_le (n := n) (q := q) (m := m) (j := k / m) g.unit.pos
  have p := (power_cut g.unit g.small (k % m) (L := lowFor n q m (k / m)) (Nat.two_pow_pos _) l).2.2
  have c0 := le_cast (K := K) (show (0 : Int) ≤ c by omega)
  rw [Ring.intCast_zero] at c0
  unfold withTerm
  dsimp only
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_pow]
  exact term_near (sign_pow g.sign k).1 c0 st.2 p

theorem turn_near {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) {k r : Nat} {a : Int} {c : Nat}
    (st : LoopState f (s : K) (val h y) h q m (k + 1) r a c) :
    let d := divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c
    LoopState f (s : K) (val h y) h q m k (r + 1)
      (if (k + 1) % m = 0 then timesPower (64 * n) (lowFor n q m (k / m)) (power (64 * n) y m) d.1 else d.1) d.2 := by
  have h0 := g.unit.pos
  have x0 := val_nonneg g.unit y
  have gm := g.group
  have w := withTerm_near g st
  have l := low_le (n := n) (q := q) (m := m) (j := (k + 1) / m) h0
  have E0 : (0 : K) ≤ errors (k + 1) + 33 / 16 := by unfold errors; split <;> grind
  have d := divided_near (L := lowFor n q m ((k + 1) / m)) (g := f (k + 1)) (Nat.two_pow_pos _) (g.pos (k + 1) (by omega)) st.1 h0 l E0 w
  dsimp only at d ⊢
  obtain ⟨c1, d⟩ := d
  refine ⟨c1, ?_⟩
  generalize divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c = z at *
  have rs := rest_small g.pos g.ratio.1 g.ratio.2 r (k + 1)
  have rd := div_small g.ratio.1 g.ratio.2 (g.pos (k + 1) (by omega))
  have sg := sign_pow g.sign k
  have fp : 0 < ((f (k + 1) : Int) : K) := cast_pos (g.pos (k + 1) (by omega))
  -- the errors
  have ers : (errors (k + 1) + 33 / 16) / ((f (k + 1) : Int) : K) + 1 + (if (k + 1) % m = 0 then 65 / 16 else 0) ≤ (errors k : K) := by
    have e1 : (errors (k + 1) : K) = 13 := by unfold errors; simp
    rw [e1]
    by_cases k0 : k = 0
    · subst k0
      have : ¬ (0 + 1) % m = 0 := by intro c; rw [Nat.mod_eq_of_lt (show 0 + 1 < m by omega)] at c; omega
      rw [ite_eq_right this]
      have o := le_cast (K := K) (show (1 : Int) ≤ f (0 + 1) by have : 1 ≤ f (0 + 1) := g.one; omega)
      rw [Ring.intCast_one] at o
      have : (13 + 33 / 16 : K) / ((f (0 + 1) : Int) : K) ≤ 13 + 33 / 16 := by
        apply le_of_mul fp
        rw [Field.div_mul_cancel (by grind)]; grind
      unfold errors; simp only [ite_true]; grind
    · have o := le_cast (K := K) (show (2 : Int) ≤ f (k + 1) by have := g.two (k + 1) (by omega); omega)
      rw [show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at o
      have : (13 + 33 / 16 : K) / ((f (k + 1) : Int) : K) ≤ (13 + 33 / 16) / 2 := by
        apply le_of_mul fp
        rw [Field.div_mul_cancel (by grind)]; grind
      unfold errors; rw [ite_eq_right k0]; split <;> grind
  have E1 : (0 : K) ≤ (errors (k + 1) + 33 / 16) / ((f (k + 1) : Int) : K) + 1 := by
    have : (0 : K) ≤ (errors (k + 1) + 33 / 16) / ((f (k + 1) : Int) : K) := by
      apply le_of_mul fp
      rw [Field.div_mul_cancel (by grind)]; grind
    grind
  have cz := le_cast (K := K) (show (0 : Int) ≤ z.2 by omega)
  rw [Ring.intCast_zero] at cz
  simp only [rest]
  -- a larger error
  have more : ∀ {v t e : K}, Near v t (((z.2 : Int) : K) * (e * groupUnit h q m (k / m))) → e ≤ errors k →
      Near v t (((z.2 : Int) : K) * (errors k * groupUnit h q m (k / m))) := by
    intro v t e nv le
    have := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.mul_le_mul_of_nonneg_right le (scale_pos (K := K) h0 q m (k / m))) cz
    unfold Near at *; constructor <;> grind
  have dm := Nat.div_add_mod k m
  have rl := Nat.mod_lt k (show 0 < m by omega)
  split
  · next md =>
    rw [ite_eq_left md] at ers
    -- the last of a group: k = m j + (m - 1)
    have k1 : k % m + 1 = m := by
      apply Classical.byContradiction
      intro c
      have : (k + 1) % m = k % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have j1 : (k + 1) / m = k / m + 1 := by
      have e : k + 1 = m * (k / m + 1) := by rw [Nat.mul_add]; omega
      conv => lhs; rw [e]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [md, Semiring.pow_zero, j1] at d
    have lo := low_le (n := n) (q := q) (m := m) (j := k / m) h0
    have pc := power_cut g.unit g.small m (L := lowFor n q m (k / m)) (Nat.two_pow_pos _) lo
    have pw := power_near g.unit g.small m
    have sd := scale_down (m := m) (j := k / m) h0 x0 g.under
    have T := mul_bound rd.1 rd.2 (show -2 ≤ 1 + rest f ((s : K) * val h y) (k + 1) r by grind) (show 1 + rest f ((s : K) * val h y) (k + 1) r ≤ 2 by grind)
    have e : (s : K) ^ (k + 1) * 1 * (1 + rest f ((s : K) * val h y) (k + 1) r) / ((f (k + 1) : Int) : K) * val h y ^ m =
        (s : K) ^ k * val h y ^ (k % m) * ((s : K) * val h y / ((f (k + 1) : Int) : K) * (1 + rest f ((s : K) * val h y) (k + 1) r)) := by
      have : val h y ^ m = val h y ^ (k % m) * val h y := by conv => lhs; rw [← k1]; rw [Semiring.pow_succ]
      rw [this, sg.2]
      simp only [Field.div_eq_mul_inv]
      grind
    rw [← e]
    apply more _ ers
    have zz : -1 ≤ (s : K) ^ (k + 1) * 1 * (1 + rest f ((s : K) * val h y) (k + 1) r) / ((f (k + 1) : Int) : K) ∧
        (s : K) ^ (k + 1) * 1 * (1 + rest f ((s : K) * val h y) (k + 1) r) / ((f (k + 1) : Int) : K) ≤ 1 := by
      have o := le_cast (K := K) (show (2 : Int) ≤ f (k + 1) by have := g.two (k + 1) (by omega); omega)
      rw [show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at o
      constructor <;> apply le_of_mul fp <;> rw [Field.div_mul_cancel (by grind)] <;> rcases (sign_pow g.sign (k + 1)).1 with e | e <;> rw [e] <;> grind
    exact timesPower_near (by omega) g.unit c1 d zz.1 zz.2 E1 (scale_pos h0 q m _) (by grind) sd lo pc
  · next md =>
    rw [ite_eq_right md] at ers
    have k1 : (k + 1) % m = k % m + 1 := by
      have : k % m + 1 < m := by
        apply Classical.byContradiction
        intro c
        apply md
        have e : k + 1 = m * (k / m + 1) := by rw [Nat.mul_add]; omega
        rw [e]; exact Nat.mul_mod_right _ _
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have j1 : (k + 1) / m = k / m := by
      have := Nat.div_add_mod (k + 1) m
      have e : m * ((k + 1) / m) = m * (k / m) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) e
    rw [k1, j1] at d
    have e : (s : K) ^ (k + 1) * val h y ^ (k % m + 1) * (1 + rest f ((s : K) * val h y) (k + 1) r) / ((f (k + 1) : Int) : K) =
        (s : K) ^ k * val h y ^ (k % m) * ((s : K) * val h y / ((f (k + 1) : Int) : K) * (1 + rest f ((s : K) * val h y) (k + 1) r)) := by
      rw [Semiring.pow_succ (val h y), sg.2]
      simp only [Field.div_eq_mul_inv]
      grind
    rw [← e]
    exact more d (by grind)

/-- The loop gives 1 + X/f(1) + X^2/(f(1) f(2)) + ..., with X = s y, and is wrong by at most 21 units. -/
theorem loop_near {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) (k : Nat) : ∀ {r : Nat} {a : Int} {c : Nat},
    LoopState f (s : K) (val h y) h q m k r a c → Near ((sumLoop f s n q m y k a c : K) * h) (1 + rest f ((s : K) * val h y) 0 (k + r)) (21 * h) := by
  induction k with
  | zero =>
    intro r a c st
    have w := withTerm_near g st
    have c1 := st.1
    have t := tdivided_near (K := K) (withTerm n q m y s 0 a c) (d := c) (by omega)
    have cp := cast_pos (K := K) (show 0 < c by omega)
    have h0 := g.unit.pos
    unfold sumLoop
    rw [Nat.zero_div, Nat.zero_mod, Semiring.pow_zero, Semiring.pow_zero, show (errors 0 : K) = 17 from rfl,
      show groupUnit h q m 0 = h by unfold groupUnit; rw [Nat.zero_mul, Nat.zero_mul, Semiring.pow_zero]; grind] at w
    rw [Nat.zero_add]
    generalize ((withTerm n q m y s 0 a c : Int) : K) = v at *
    generalize (((withTerm n q m y s 0 a c).tdiv c : Int) : K) = z at *
    generalize rest f ((s : K) * val h y) 0 r = R at *
    generalize ((c : Int) : K) = C at *
    have := near_mul t (c := h) (d := h) (by grind) (Std.IsPreorder.le_refl _)
    have hc := OrderedRing.mul_pos cp h0
    unfold Near at *
    constructor <;> apply le_of_mul cp <;> grind
  | succ k ih =>
    intro r a c st
    unfold sumLoop
    have := ih (turn_near g st)
    rwa [show k + (r + 1) = k + 1 + r by omega] at this

/-- The whole loop, for N terms -/
theorem series_loop {f : Nat → Nat} {s : Int} {n q m y : Nat} {h : K} (g : LoopGood f s n q m y h) (N : Nat) :
    Near ((sumLoop f s n q m y (N - 1) 0 1 : K) * h) (1 + sum (fun j => (s : K) * val h y / ((f j : Int) : K)) 0 (N - 1)) (21 * h) := by
  rw [← rest_sum]
  refine loop_near g (N - 1) (r := 0) ⟨Nat.le_refl 1, ?_⟩
  have p := scale_pos g.unit.pos q m ((N - 1) / m)
  have e : (0 : K) ≤ errors (N - 1) := by unfold errors; split <;> grind
  have := OrderedRing.mul_nonneg e p
  simp only [rest]
  rw [Ring.intCast_zero, show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one]
  unfold Near; constructor <;> grind

/-! ### The tables -/

theorem unit_is {W : Nat} {h : K} (u : Unit W h) : h = 2 ^ (-(W : Int)) := by
  have o := u.one
  have p := pow_pos (K := K) W
  rw [Field.zpow_neg_natCast]
  generalize (2 : K) ^ W = N at *
  grind

/-- `inside_exp` for `within` -/
theorem within_exp {e : K → K} (he : IsExp e) {m k p : Int} (hp : 0 < p) {a b s : Nat}
    (t : within (expLong { m := m, r := 0, e := k } p) a b s = true) :
    ((a : Int) : K) ≤ e ((m : K) * 2 ^ k) * 2 ^ s ∧ e ((m : K) * 2 ^ k) * 2 ^ s ≤ ((b : Int) : K) := by
  unfold within at t
  split at t
  · next c hc =>
    have t := _root_.of_decide_eq_true t
    obtain ⟨t0, t1, t2, t3⟩ := t
    have hv := expLong_sound he hp point hc
    unfold Holds at hv
    obtain ⟨n, hn⟩ : ∃ n : Nat, c.e = n - (5000 : Nat) := ⟨(c.e + 5000).toNat, by omega⟩
    rw [show (c.e + 5000).toNat = n by omega] at t1 t2
    have t1 := le_cast (K := K) t1
    have t2 := le_cast (K := K) t2
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, cast_pow] at t1 t2
    have pw : (2 : K) ^ c.e * 2 ^ (5000 : Nat) = 2 ^ n := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, hn, ← Field.zpow_natCast]; congr 1; omega
    have p400 := Std.le_of_lt (pow_pos (K := K) 5000)
    have v1 := OrderedRing.mul_le_mul_of_nonneg_right hv.1 p400
    have v2 := OrderedRing.mul_le_mul_of_nonneg_right hv.2 p400
    rw [Semiring.mul_assoc, pw] at v1 v2
    have sp : (2 : K) ^ 5000 = 2 ^ s * 2 ^ (5000 - s) := by rw [← Semiring.pow_add]; congr 1; omega
    rw [sp, ← Semiring.mul_assoc] at v1 v2
    constructor <;> apply le_of_mul (pow_pos (K := K) (5000 - s))
    · exact Std.le_trans t1 v1
    · exact Std.le_trans v2 t2
  · cases t

/-- R is y 2^4900, too small by at most E -/
def Below (R E : Nat) (y : K) : Prop := ((R : Int) : K) ≤ y * 2 ^ 4900 ∧ y * 2 ^ 4900 ≤ ((R : Int) : K) + ((E : Int) : K)

theorem nat_cast_nonneg (n : Nat) : (0 : K) ≤ ((n : Int) : K) := by
  have := le_cast (K := K) (show (0 : Int) ≤ n by omega); rwa [Ring.intCast_zero] at this

theorem chain_near {R E : Nat} (hE : 1 ≤ E) {y : K} (y0 : 0 ≤ y) (y2 : y ≤ 2) (b : Below R E y) (i : Nat) :
    Below (upTo R i) (4 ^ i * E) (y ^ i) ∧ y ^ i ≤ 2 ^ i ∧ 0 ≤ y ^ i := by
  have B0 := pow_pos (K := K) 4900
  have E1 := le_cast (K := K) (show (1 : Int) ≤ E by omega)
  rw [Ring.intCast_one] at E1
  induction i with
  | zero =>
    unfold upTo Below
    rw [Nat.pow_zero, Nat.one_mul, cast_nat_pow, Semiring.pow_zero, Semiring.pow_zero]
    refine ⟨⟨by grind, by grind⟩, by grind, by grind⟩
  | succ i ih =>
    obtain ⟨⟨c1, c2⟩, p2, p0⟩ := ih
    obtain ⟨r1, r2⟩ := b
    have d1 := le_cast (K := K) (show ((upTo R i * R / 2 ^ 4900 : Nat) : Int) * (2 ^ 4900 : Nat) ≤ (upTo R i : Int) * R by
      exact_mod_cast Nat.div_mul_le_self (upTo R i * R) (2 ^ 4900))
    have d2 := le_cast (K := K) (show (upTo R i : Int) * R ≤ ((upTo R i * R / 2 ^ 4900 : Nat) : Int) * (2 ^ 4900 : Nat) + (2 ^ 4900 : Nat) by
      exact_mod_cast Nat.le_of_lt (Nat.lt_div_mul_add (a := upTo R i * R) (Nat.two_pow_pos 4900)))
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_nat_pow] at d1
    rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, cast_nat_pow] at d2
    have pf : (((4 ^ i : Nat) : Int) : K) = 2 ^ i * 2 ^ i := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow, Int.natCast_mul, Ring.intCast_mul, cast_nat_pow]
    have p1 : (1 : K) ≤ 2 ^ i := by
      have := le_cast (K := K) (show (1 : Int) ≤ (2 ^ i : Nat) by have := Nat.two_pow_pos i; omega)
      rwa [Ring.intCast_one, cast_nat_pow] at this
    unfold Below upTo
    rw [show 4 ^ (i + 1) * E = 4 ^ i * 4 * E by rw [Nat.pow_succ 4 i], Int.natCast_mul, Int.natCast_mul, Ring.intCast_mul, Ring.intCast_mul, pf, Semiring.pow_succ y i, Semiring.pow_succ (2 : K) i,
      show (((4 : Nat) : Int) : K) = 4 from Ring.intCast_ofNat 4]
    rw [Int.natCast_mul, Ring.intCast_mul, pf] at c2
    have C0 := nat_cast_nonneg (K := K) (upTo R i)
    have R0 := nat_cast_nonneg (K := K) R
    generalize ((upTo R i * R / 2 ^ 4900 : Nat) : Int) = q at *
    generalize ((upTo R i : Nat) : Int) = C' at *
    generalize ((q : Int) : K) = Q at *
    generalize ((C' : Int) : K) = C at *
    generalize ((R : Int) : K) = ρ at *
    generalize ((E : Int) : K) = ε at *
    generalize (2 : K) ^ 4900 = B at *
    generalize (2 : K) ^ i = T at *
    generalize y ^ i = Y at *
    clear hE pf
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left p2 y0
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right y2 (show 0 ≤ T by grind)
    have m3 := OrderedRing.mul_nonneg p0 y0
    refine ⟨⟨?_, ?_⟩, by grind, m3⟩
    · apply le_of_mul B0
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left r1 C0
      have a2 := OrderedRing.mul_le_mul_of_nonneg_right c1 (show 0 ≤ y * B by grind)
      grind
    · apply le_of_mul B0
      -- Y y B^2 = C y B + (Y B - C) y B <= C (R + E) + T^2 E y B, and C <= Y B <= T B
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left r2 C0
      have a2 := OrderedRing.mul_le_mul_of_nonneg_right c2 (show 0 ≤ y * B by grind)
      have a3 := OrderedRing.mul_le_mul_of_nonneg_right c1 (show 0 ≤ ε by grind)
      have b0 := OrderedRing.mul_nonneg (Std.le_of_lt B0) (show 0 ≤ ε by grind)
      have a4 := OrderedRing.mul_le_mul_of_nonneg_right p2 b0
      have t2 := OrderedRing.mul_le_mul_of_nonneg_left p1 (show 0 ≤ T by grind)
      have a5 := OrderedRing.mul_le_mul_of_nonneg_right t2 b0
      have a6 := OrderedRing.mul_le_mul_of_nonneg_right y2 (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ T by grind) (show 0 ≤ T by grind)) b0)
      have a7 := OrderedRing.mul_le_mul_of_nonneg_left E1 (Std.le_of_lt B0)
      have a8 := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ T * T by grind) b0
      clear r1 r2 c1 c2 m1 m2 m3 y0 y2 d1
      grind

theorem exp_times {e : K → K} (he : IsExp e) (d : K) (i : Nat) : e (((i : Int) : K) * d) = e d ^ i := by
  induction i with
  | zero => rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show (0 : K) * d = 0 by grind, exp_zero he, Semiring.pow_zero]
  | succ i ih =>
    rw [Semiring.pow_succ, ← ih, ← he.add, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one]
    congr 1; grind

theorem exp_part_small {e : K → K} (he : IsExp e) {b : Nat} (hb : 1 ≤ b) : 0 ≤ e (2 ^ (-(b : Int))) ∧ e (2 ^ (-(b : Int))) ≤ 2 := by
  have p := zpow_pos (K := K) (-(b : Int))
  have q := zpow_mono (K := K) (show -(b : Int) ≤ -(1 : Nat) by omega)
  rw [Field.zpow_neg_natCast 2 1] at q
  have := exp_small he (d := 2 ^ (-(b : Int))) (t := 2 ^ (-(b : Int))) (by grind) (Std.IsPreorder.le_refl _) (by grind)
  constructor <;> grind

/-- e^(2^-15), e^(2^-10) and e^(2^-5) -/
theorem steps_near {e : K → K} (he : IsExp e) : Below expStep 1 (e (2 ^ (-(15 : Nat) : Int))) ∧ Below expStep10 (4 ^ 32 * 1) (e (2 ^ (-(10 : Nat) : Int))) ∧
    Below expStep5 (4 ^ 32 * (4 ^ 32 * 1)) (e (2 ^ (-(5 : Nat) : Int))) := by
  have w := within_exp he (by omega) stepRight
  rw [Ring.intCast_one, show (1 : K) * 2 ^ (-15 : Int) = 2 ^ (-(15 : Nat) : Int) by rw [show (-15 : Int) = -(15 : Nat) by rfl]; grind] at w
  have a : Below expStep 1 (e (2 ^ (-(15 : Nat) : Int))) := by
    refine ⟨w.1, ?_⟩
    have := w.2
    rwa [show ((expStep + 1 : Nat) : Int) = (expStep : Int) + ((1 : Nat) : Int) by rfl, Ring.intCast_add] at this
  have up : ∀ b : Nat, e (2 ^ (-(b : Int))) ^ 32 = e (2 ^ (5 - (b : Int))) := by
    intro b
    rw [← exp_times he, show (((32 : Nat) : Int) : K) = 32 from Ring.intCast_ofNat 32, show 5 - (b : Int) = 5 + -(b : Int) by omega, Field.zpow_add two_ne,
      show ((2 : K) ^ (5 : Int)) = 2 ^ (5 : Nat) from Field.zpow_natCast 2 5]
    congr 1; grind
  have s15 := exp_part_small he (b := 15) (by decide)
  have s10 := exp_part_small he (b := 10) (by decide)
  have b := (chain_near (by decide) s15.1 s15.2 a 32).1
  rw [up 15] at b
  have c := (chain_near (by decide) s10.1 s10.2 b 32).1
  rw [up 10] at c
  exact ⟨a, b, c⟩

/-- A number of a table with W bits: y 2^(W-1), cut off -/
theorem entry_near {W : Nat} (l : W ≤ 4608) {h : K} (u : Unit W h) {R E E' i A : Nat} {e : K → K} (he : IsExp e) {b : Nat} (hb : 1 ≤ b) (hE : 1 ≤ E)
    (s : Below R E (e (2 ^ (-(b : Int))))) (hi : i ≤ 32) (hE' : 4 ^ 32 * E ≤ E') (c : cutOff (upTo R i) E' A = true) :
    2 * val h (A / 2 ^ (4608 - W)) ≤ e (((i : Int) : K) * 2 ^ (-(b : Int))) ∧
    e (((i : Int) : K) * 2 ^ (-(b : Int))) ≤ 2 * val h (A / 2 ^ (4608 - W)) + 2 * h := by
  have sm := exp_part_small he hb
  have n := (chain_near hE sm.1 sm.2 s i).1
  rw [← exp_times he] at n
  generalize e (((i : Int) : K) * 2 ^ (-(b : Int))) = y at *
  have c := _root_.of_decide_eq_true c
  have hp := Nat.two_pow_pos (4608 - W)
  have q1 := Nat.div_mul_le_self A (2 ^ (4608 - W))
  have q2 : A + 1 ≤ (A / 2 ^ (4608 - W) + 1) * 2 ^ (4608 - W) := by
    have := Nat.lt_div_mul_add (a := A) hp
    rw [Nat.add_mul]; omega
  have ee : 4 ^ i * E ≤ E' := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)) hE'
  generalize A / 2 ^ (4608 - W) = D at *
  have a1 : D * (2 ^ (4608 - W) * 2 ^ 293) ≤ upTo R i := by
    rw [← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right _ q1) c.1
  have a2 : upTo R i + 4 ^ i * E ≤ (D + 1) * (2 ^ (4608 - W) * 2 ^ 293) := by
    rw [← Nat.mul_assoc]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_right (2 ^ 293) q2)
  obtain ⟨n1, n2⟩ := n
  have a1 := le_cast (K := K) (show ((D * (2 ^ (4608 - W) * 2 ^ 293) : Nat) : Int) ≤ (upTo R i : Nat) by exact_mod_cast a1)
  have a2 := le_cast (K := K) (show ((upTo R i + 4 ^ i * E : Nat) : Int) ≤ (((D + 1) * (2 ^ (4608 - W) * 2 ^ 293) : Nat) : Int) by exact_mod_cast a2)
  rw [← Nat.pow_add, Int.natCast_mul, Ring.intCast_mul, cast_nat_pow] at a1
  rw [← Nat.pow_add, Int.natCast_mul, Ring.intCast_mul, cast_nat_pow, Int.natCast_add, Ring.intCast_add, Int.natCast_add, Ring.intCast_add,
    show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one] at a2
  have pw : (2 : K) ^ 4900 * h = 2 ^ (4608 - W + 293) * (1 / 2) := by
    have o := u.one
    have e1 : (2 : K) ^ 4900 = 2 ^ (4608 - W + 292) * 2 ^ W := by rw [← Semiring.pow_add]; congr 1; omega
    have e2 : (2 : K) ^ (4608 - W + 293) = 2 ^ (4608 - W + 292) * 2 := by rw [← Semiring.pow_succ]
    rw [e1, e2]; grind
  have pp := pow_pos (K := K) (4608 - W + 293)
  have x1 := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans a1 n1) (Std.le_of_lt u.pos)
  have x2 := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans n2 a2) (Std.le_of_lt u.pos)
  rw [Semiring.mul_assoc y, pw] at x1 x2
  unfold val
  generalize (2 : K) ^ (4608 - W + 293) = P at *
  generalize ((D : Int) : K) = δ at *
  constructor <;> apply le_of_mul pp <;> grind

theorem sizesF : (∀ i : Nat, i < 23 → fixed32.getD i 0 ≤ 2 ^ 4608) ∧ (∀ j : Nat, j < 32 → fixed1024.getD j 0 * 20 ≤ 11 * 2 ^ 4608) ∧
    (∀ j : Nat, j < 32 → fixed32768.getD j 0 * 100 ≤ 51 * 2 ^ 4608) := by decide +kernel

theorem cut_small {W : Nat} (l : W ≤ 4608) {h : K} (u : Unit W h) {A a b : Nat} (s : A * b ≤ a * 2 ^ 4608) :
    val h (A / 2 ^ (4608 - W)) * ((b : Int) : K) ≤ ((a : Int) : K) := by
  have q := Nat.mul_le_mul_right b (Nat.div_mul_le_self A (2 ^ (4608 - W)))
  generalize A / 2 ^ (4608 - W) = D at *
  have r : D * b * 2 ^ (4608 - W) ≤ a * 2 ^ W * 2 ^ (4608 - W) := by
    rw [Nat.mul_assoc a, ← Nat.pow_add, show W + (4608 - W) = 4608 by omega, Nat.mul_right_comm]
    exact Nat.le_trans q s
  have r := val_mono u (Nat.le_of_mul_le_mul_right r (Nat.two_pow_pos _))
  rwa [val_mul, Nat.mul_comm a, val_mul, val_all u, show (1 : K) * ((a : Int) : K) = ((a : Int) : K) by grind] at r

/-! ### e^t -/

theorem groups_two (N m : Nat) (h : 2 ≤ m) : 2 ≤ groups N m := by
  unfold groups
  split
  · exact groups_two N (m + 1) (by omega)
  · exact h
termination_by 19 - m

theorem good_exp {n U : Nat} {h : K} (n4 : 4 ≤ n) (u : Unit (64 * n) h) (hU : U ≤ 2 ^ (64 * n - 15)) (N : Nat) :
    LoopGood (fun k => k) 1 n 15 (groups N) U h := by
  have x := val_mono u hU
  have e : val h (2 ^ (64 * n - 15)) * 2 ^ 15 = 1 := by
    have o := u.one
    unfold val; rw [cast_nat_pow]
    have : (2 : K) ^ (64 * n) = 2 ^ (64 * n - 15) * 2 ^ 15 := by rw [← Semiring.pow_add]; congr 1; omega
    rw [this] at o; grind
  refine ⟨u, by grind, by grind, Or.inl Ring.intCast_one, Nat.le_refl _, fun j hj => hj, groups_two N 2 (Nat.le_refl _)⟩

/-- The loop gives e^u, but for 23 units. -/
theorem series_exp {e : K → K} (he : IsExp e) {n U : Nat} {h : K} (n4 : 4 ≤ n) (u : Unit (64 * n) h) (hU : U ≤ 2 ^ (64 * n - 15)) (lU : U < 2 ^ (64 * n - 15)) :
    let N := terms (fun k => k) 15 (64 * n : Nat) 1 0
    Near ((sumLoop (fun k => k) 1 n 15 (groups N) U (N - 1) 0 1 : K) * h) (e (val h U)) (23 * h) := by
  dsimp only
  have pos : ∀ j, 0 < j → 0 < (fun k : Nat => k) j := fun j hj => hj
  obtain ⟨n1, nw⟩ := terms_spec (q := 15) (w := ((64 * n : Nat) : Int)) pos (by omega) 1 (by omega) 0 rfl (by omega)
  generalize terms (fun k => k) 15 ((64 * n : Nat) : Int) 1 0 = N at *
  have g := good_exp n4 u hU N
  have l := series_loop g N
  have hx : ((U : Int) : K) * 2 ^ (-((64 * n : Nat) : Int)) = val h U := by rw [← unit_is u]; rfl
  have p := prod_le (K := K) pos (U : Int) (64 * n) N
  rw [ratio_id, hx, show (U : Int).natAbs = U by omega] at p
  have lU : len U ≤ (64 * n : Nat) - 15 := by
    by_cases U0 : U = 0
    · subst U0; rw [show len 0 = 0 by decide]; omega
    · have a := (len_le (show 0 < U by omega)).1
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt a lU)
      omega
  have m := zpow_mono (K := K) (show -((((64 * n : Nat) : Int) - len U) * N + lens (fun k => k) N) ≤ -((64 * n : Nat) : Int) by
    have := Int.mul_le_mul_of_nonneg_right (show (15 : Int) ≤ ((64 * n : Nat) : Int) - len U by omega) (show (0 : Int) ≤ N by omega)
    omega)
  rw [← unit_is u] at m
  have x0 := val_nonneg u U
  have xs := g.small
  have s := series_near he (x := val h U) (n := N) (t := h) (by grind) (by grind) n1 (by grind) (by grind)
  have last : sum (fun j => val h U / ((j : Int) : K)) 0 N = sum (fun j => val h U / ((j : Int) : K)) 0 (N - 1) + prod (fun j => val h U / ((j : Int) : K)) 0 N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rfl
  rw [show ((1 : Int) : K) = 1 from Ring.intCast_one, show (1 : K) * val h U = val h U by grind] at l
  unfold Near at *
  constructor <;> grind

theorem digits_of {W T : Nat} (l : 15 ≤ W) : T = T / 2 ^ (W - 5) * 2 ^ (W - 5) + T / 2 ^ (W - 10) % 32 * 2 ^ (W - 10) + T / 2 ^ (W - 15) % 32 * 2 ^ (W - 15) + T % 2 ^ (W - 15) := by
  have p1 : 2 ^ (W - 10) = 2 ^ (W - 15) * 32 := by rw [show W - 10 = W - 15 + 5 by omega, Nat.pow_add]
  have p2 : 2 ^ (W - 5) = 2 ^ (W - 15) * 1024 := by rw [show W - 5 = W - 15 + 10 by omega, Nat.pow_add]
  have a := Nat.div_add_mod T (2 ^ (W - 15))
  rw [p1, p2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  generalize T / 2 ^ (W - 15) = q at *
  generalize 2 ^ (W - 15) = P at *
  generalize T % P = r at *
  have b : q = q / 1024 * 1024 + q / 32 % 32 * 32 + q % 32 := by omega
  rw [← a]
  conv => lhs; rw [b]
  grind

theorem productF_near {W A B : Nat} {h : K} (u : Unit W h) : val h A * val h B - h ≤ val h (A * B / 2 ^ W) ∧ val h (A * B / 2 ^ W) ≤ val h A * val h B := by
  have q := prod_near u (A := A) (B := B) (H := A * B / 2 ^ W) (c := 1) (Nat.div_mul_le_self _ _)
    (by have := Nat.lt_div_mul_add (a := A * B) (Nat.two_pow_pos W); rw [Nat.add_mul]; omega)
  rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one] at q
  constructor <;> grind

theorem partF_near {e : K → K} (he : IsExp e) {n T : Nat} {h : K} (n4 : 4 ≤ n) (n72 : n ≤ 72) (u : Unit (64 * n) h) (ht : T < 23 * 2 ^ (64 * n - 5)) :
    Near (8 * val h (expPartF n T)) (e (val h T)) (120 * h) ∧ 0 ≤ e (val h T) ∧ e (val h T) ≤ 5 / 2 := by
  have wl : 64 * n ≤ 4608 := by omega
  have hp := u.pos
  have hs := u.small
  have i1 : T / 2 ^ (64 * n - 5) < 23 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have j1 := Nat.mod_lt (T / 2 ^ (64 * n - 10)) (show 0 < 32 by decide)
  have l1 := Nat.mod_lt (T / 2 ^ (64 * n - 15)) (show 0 < 32 by decide)
  have lu := Nat.mod_lt T (Nat.two_pow_pos (64 * n - 15))
  have ser := series_exp he n4 u (Nat.le_of_lt lu) lu
  have xs := (good_exp n4 u (Nat.le_of_lt lu) 1).under
  have x0 := val_nonneg u (T % 2 ^ (64 * n - 15))
  obtain ⟨s15, s10, s5⟩ := steps_near he
  have a1 := entry_near wl u he (by decide) (by decide) s5 (show T / 2 ^ (64 * n - 5) ≤ 32 by omega) (by decide) (tabF32 _ i1)
  have b1 := entry_near wl u he (by decide) (by decide) s10 (Nat.le_of_lt j1) (by decide) (tabF1024 _ j1)
  have c1 := entry_near wl u he (by decide) (by decide) s15 (Nat.le_of_lt l1) (by decide) (tabF32768 _ l1)
  have sa := cut_small wl u (a := 1) (b := 1) (A := fixed32.getD (T / 2 ^ (64 * n - 5)) 0) (by have := sizesF.1 _ i1; omega)
  have sb := cut_small wl u (sizesF.2.1 _ j1)
  have sc := cut_small wl u (sizesF.2.2 _ l1)
  have vt : val h T = ((T / 2 ^ (64 * n - 5) : Nat) : Int) * (2 : K) ^ (-(5 : Nat) : Int) + ((T / 2 ^ (64 * n - 10) % 32 : Nat) : Int) * (2 : K) ^ (-(10 : Nat) : Int) +
      ((T / 2 ^ (64 * n - 15) % 32 : Nat) : Int) * (2 : K) ^ (-(15 : Nat) : Int) + val h (T % 2 ^ (64 * n - 15)) := by
    have c : ∀ b : Nat, b ≤ 64 * n → (2 : K) ^ (-(b : Int)) = 2 ^ (64 * n - b) * h := by
      intro b hb
      rw [unit_is u, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
    rw [c 5 (by omega), c 10 (by omega), c 15 (by omega)]
    conv => lhs; rw [digits_of (W := 64 * n) (T := T) (by omega)]
    rw [val_add, val_add, val_add, val_mul, val_mul, val_mul, cast_nat_pow, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  rw [vt, he.add, he.add, he.add]
  unfold expPartF
  dsimp only at ser ⊢
  generalize sumLoop (fun k => k) 1 n 15 (groups (terms (fun k => k) 15 ((64 * n : Nat) : Int) 1 0)) (T % 2 ^ (64 * n - 15)) (terms (fun k => k) 15 ((64 * n : Nat) : Int) 1 0 - 1) 0 1 = a at *
  have ex := exp_small he (d := val h (T % 2 ^ (64 * n - 15))) (t := 1 / 32768) (by grind) (by grind) (by grind)
  clear vt
  generalize e (((T / 2 ^ (64 * n - 5) : Nat) : Int) * (2 : K) ^ (-(5 : Nat) : Int)) = e1 at *
  generalize e (((T / 2 ^ (64 * n - 10) % 32 : Nat) : Int) * (2 : K) ^ (-(10 : Nat) : Int)) = e2 at *
  generalize e (((T / 2 ^ (64 * n - 15) % 32 : Nat) : Int) * (2 : K) ^ (-(15 : Nat) : Int)) = e3 at *
  generalize e (val h (T % 2 ^ (64 * n - 15))) = y at *
  -- a is not below 0
  have a0 : 0 ≤ a := by
    apply Classical.byContradiction
    intro c
    have := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) (show a ≤ 0 by omega)) (Std.le_of_lt hp)
    rw [Ring.intCast_zero] at this
    unfold Near at ser; grind
  have va : val h a.toNat = (a : K) * h := by unfold val; rw [Int.toNat_of_nonneg a0]
  rw [← va] at ser
  generalize a.toNat = A at *
  clear va a0 s15 s10 s5 i1 j1 l1 lu ht
  generalize fixed32.getD (T / 2 ^ (64 * n - 5)) 0 / 2 ^ (4608 - 64 * n) = t1 at *
  generalize fixed1024.getD (T / 2 ^ (64 * n - 10) % 32) 0 / 2 ^ (4608 - 64 * n) = t2 at *
  generalize fixed32768.getD (T / 2 ^ (64 * n - 15) % 32) 0 / 2 ^ (4608 - 64 * n) = t3 at *
  have n1 := productF_near u (A := t1) (B := t2)
  have n2 := productF_near u (A := t1 * t2 / 2 ^ (64 * n)) (B := t3)
  have n3 := productF_near u (A := A) (B := t1 * t2 / 2 ^ (64 * n) * t3 / 2 ^ (64 * n))
  have A0 := val_nonneg u t1
  have B0 := val_nonneg u t2
  have C0 := val_nonneg u t3
  have D0 := val_nonneg u (t1 * t2 / 2 ^ (64 * n))
  have E0 := val_nonneg u (t1 * t2 / 2 ^ (64 * n) * t3 / 2 ^ (64 * n))
  have S0 := val_nonneg u A
  rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one] at sa
  rw [show (((20 : Nat) : Int) : K) = 20 from Ring.intCast_ofNat 20, show (((11 : Nat) : Int) : K) = 11 from Ring.intCast_ofNat 11] at sb
  rw [show (((100 : Nat) : Int) : K) = 100 from Ring.intCast_ofNat 100, show (((51 : Nat) : Int) : K) = 51 from Ring.intCast_ofNat 51] at sc
  generalize val h (A * (t1 * t2 / 2 ^ (64 * n) * t3 / 2 ^ (64 * n)) / 2 ^ (64 * n)) = z at *
  generalize val h (t1 * t2 / 2 ^ (64 * n) * t3 / 2 ^ (64 * n)) = ε at *
  generalize val h (t1 * t2 / 2 ^ (64 * n)) = δ at *
  generalize val h t1 = α at *
  generalize val h t2 = β at *
  generalize val h t3 = γ at *
  generalize val h A = σ at *
  clear x0 xs
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hs (Std.le_of_lt hp)
  have hh0 := OrderedRing.mul_nonneg (Std.le_of_lt hp) (Std.le_of_lt hp)
  -- the product of the first two tables
  have p1 : -(11 * h) ≤ 4 * δ - e1 * e2 ∧ 4 * δ - e1 * e2 ≤ 0 ∧ 0 ≤ e1 * e2 ∧ e1 * e2 ≤ 23 / 10 := by
    have e10 : 0 ≤ e1 := by grind
    have e20 : 0 ≤ e2 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left b1.1 (show 0 ≤ 2 * α by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right a1.1 e20
    have m3 := OrderedRing.mul_le_mul_of_nonneg_right a1.2 e20
    have m4 := OrderedRing.mul_le_mul_of_nonneg_left b1.2 (show 0 ≤ 2 * α + 2 * h by grind)
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show α ≤ 1 by grind) (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right (show β ≤ 11 / 20 by grind) (Std.le_of_lt hp)
    have m8 := OrderedRing.mul_le_mul_of_nonneg_left (show β ≤ 11 / 20 by grind) A0
    have m9 := OrderedRing.mul_nonneg e10 e20
    clear ser ex n2 n3 c1 sc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  generalize e1 * e2 = P at *
  clear a1 b1 sa sb n1 A0 B0
  -- and of all three
  have p2 : -(25 * h) ≤ 8 * ε - P * e3 ∧ 8 * ε - P * e3 ≤ 0 ∧ 0 ≤ P * e3 ∧ P * e3 ≤ 12 / 5 := by
    have e30 : 0 ≤ e3 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left c1.1 (show 0 ≤ 4 * δ by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right (show 4 * δ ≤ P by grind) e30
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left c1.2 p1.2.2.1
    have m4 := OrderedRing.mul_le_mul_of_nonneg_right (show P ≤ 4 * δ + 11 * h by grind) C0
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right p1.2.2.2 (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right (show γ ≤ 51 / 100 by grind) (Std.le_of_lt hp)
    have m7 := OrderedRing.mul_le_mul_of_nonneg_left (show γ ≤ 51 / 100 by grind) p1.2.2.1
    have m9 := OrderedRing.mul_nonneg p1.2.2.1 e30
    clear ser ex n3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  generalize P * e3 = R at *
  clear c1 sc n2 C0 p1 D0
  -- all together
  unfold Near at *
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left (show σ ≤ y + 23 * h by grind) p2.2.2.1
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left (show y - 23 * h ≤ σ by grind) p2.2.2.1
  have m3 := OrderedRing.mul_le_mul_of_nonneg_left (show 8 * ε ≤ R by grind) S0
  have m4 := OrderedRing.mul_le_mul_of_nonneg_left (show R - 25 * h ≤ 8 * ε by grind) S0
  have m5 := OrderedRing.mul_le_mul_of_nonneg_right p2.2.2.2 (Std.le_of_lt hp)
  have m6 := OrderedRing.mul_le_mul_of_nonneg_right (show σ ≤ 101 / 100 by grind) (Std.le_of_lt hp)
  have m7 := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ 1 + 1 / 16384 by grind) p2.2.2.1
  have m8 := OrderedRing.mul_nonneg p2.2.2.1 (show 0 ≤ y by grind)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

/-! ### The reduction by log 2 -/

/-- log 2, as the table has it for n limbs -/
def tableLF (n : Nat) : K := (((logTwoFixed / 2 ^ (4608 - 64 * n) : Nat) : Int) : K) * 2 ^ (-((64 * n + 64 : Nat) : Int))

theorem table_logF {e : K → K} (he : IsExp e) {n : Nat} (n72 : n ≤ 72) {h : K} (u : Unit (64 * n) h) : IsTwo e h (tableLF n) := by
  have t := within_exp he (by omega) tabFLog
  have o := u.one
  have hp := u.pos
  have hs := u.small
  unfold tableLF IsTwo
  rw [show ((2 ^ 4651 - 1 : Nat) : Int) = 2 ^ 4651 - 1 by decide +kernel, show ((2 ^ 4651 + 1 : Nat) : Int) = 2 ^ 4651 + 1 by decide +kernel,
    Ring.intCast_sub, Ring.intCast_add, Ring.intCast_one, cast_pow, show (2 : K) ^ 4651 = 2 ^ 4650 * 2 from Semiring.pow_succ 2 4650] at t
  -- 2^-4650 counts for nothing
  have tiny : 1 ≤ h / 1099511627776 * 2 ^ 4650 := by
    have a := zpow_mono (K := K) (show (0 : Int) ≤ -((64 * n : Nat) : Int) + (4650 - 40) by omega)
    rw [Field.zpow_zero, Field.zpow_add two_ne, ← unit_is u, show ((2 : K) ^ (4650 - 40 : Int)) = 2 ^ (4610 : Nat) from Field.zpow_natCast 2 4610] at a
    rw [show (2 : K) ^ 4650 = 2 ^ 4610 * 2 ^ 40 by rw [← Semiring.pow_add]]
    grind
  have p := pow_pos (K := K) 4650
  -- the digits that are cut off
  have cut : ∃ d : K, ((logTwoFixed : Int) : K) * 2 ^ (-4672 : Int) = (((logTwoFixed / 2 ^ (4608 - 64 * n) : Nat) : Int) : K) * 2 ^ (-((64 * n + 64 : Nat) : Int)) + d ∧
      0 ≤ d ∧ d ≤ h / 18446744073709551616 := by
    have q1 := Nat.div_mul_le_self logTwoFixed (2 ^ (4608 - 64 * n))
    have q2 := Nat.le_of_lt (Nat.lt_div_mul_add (a := logTwoFixed) (Nat.two_pow_pos (4608 - 64 * n)))
    generalize logTwoFixed / 2 ^ (4608 - 64 * n) = D at *
    generalize logTwoFixed = L at *
    have q1 := le_cast (K := K) (show ((D * 2 ^ (4608 - 64 * n) : Nat) : Int) ≤ (L : Int) by exact_mod_cast q1)
    have q2 := le_cast (K := K) (show (L : Int) ≤ ((D * 2 ^ (4608 - 64 * n) + 2 ^ (4608 - 64 * n) : Nat) : Int) by exact_mod_cast q2)
    rw [Int.natCast_mul, Ring.intCast_mul, cast_nat_pow] at q1
    rw [Int.natCast_add, Ring.intCast_add, Int.natCast_mul, Ring.intCast_mul, cast_nat_pow] at q2
    have pz := zpow_pos (K := K) (-4672)
    have q1 := OrderedRing.mul_le_mul_of_nonneg_right q1 (Std.le_of_lt pz)
    have q2 := OrderedRing.mul_le_mul_of_nonneg_right q2 (Std.le_of_lt pz)
    have e1 : (2 : K) ^ (4608 - 64 * n) * 2 ^ (-4672 : Int) = 2 ^ (-((64 * n + 64 : Nat) : Int)) := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
    have e2 : (2 : K) ^ (-((64 * n + 64 : Nat) : Int)) = h / 18446744073709551616 := by
      rw [show -((64 * n + 64 : Nat) : Int) = -((64 * n : Nat) : Int) + -((64 : Nat) : Int) by omega, Field.zpow_add two_ne, ← unit_is u, Field.zpow_neg_natCast 2 64]
      grind
    refine ⟨((L : Int) : K) * 2 ^ (-4672 : Int) - ((D : Int) : K) * 2 ^ (-((64 * n + 64 : Nat) : Int)), by grind, ?_, ?_⟩
    · rw [Semiring.mul_assoc, e1] at q1; grind
    · rw [Semiring.right_distrib, Semiring.mul_assoc, e1] at q2; rw [e2] at q2 ⊢; grind
  obtain ⟨d, xd, d0, d1⟩ := cut
  rw [xd, he.add] at t
  have ed := exp_small he (d := d) (t := h / 18446744073709551616) (by grind) d1 (by grind)
  generalize e ((((logTwoFixed / 2 ^ (4608 - 64 * n) : Nat) : Int) : K) * 2 ^ (-((64 * n + 64 : Nat) : Int))) = y at *
  generalize e d = D at *
  generalize (2 : K) ^ 4650 = P at *
  clear xd o d0 d1
  have b1 : 2 - h / 1099511627776 ≤ y * D := by apply le_of_mul p; grind
  have b2 : y * D ≤ 2 + h / 1099511627776 := by apply le_of_mul p; grind
  have y0 : 0 ≤ y := by
    apply Classical.byContradiction
    intro c
    have := OrderedRing.mul_le_mul_of_nonneg_right (show y ≤ 0 by grind) (show 0 ≤ D by grind)
    grind
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left ed.1 y0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left ed.2 y0
  have y3 : y ≤ 3 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 9 / 10 ≤ D by grind) y0
    grind
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right y3 (Std.le_of_lt hp)
  have m4 := OrderedRing.mul_nonneg y0 (Std.le_of_lt hp)
  constructor <;> grind

theorem reducedF_near {n : Nat} (n4 : 4 ≤ n) {h : K} (u : Unit (64 * n) h) {V : Nat} (lv : V < 2 ^ (64 * n + 20)) {neg : Bool} {t : Nat} {k : Int} (r : reducedF n V neg = some (t, k)) :
    k.natAbs ≤ 2 ^ 22 ∧ -h ≤ (if neg then -val h V else val h V) - ((k : K) * tableLF n + val h t) ∧
    (if neg then -val h V else val h V) - ((k : K) * tableLF n + val h t) ≤ 2 * h := by
  unfold reducedF at r
  dsimp only at r
  have kl : V / 2 ^ (64 * n - 40) * 0xb8aa3b295c17f0bb / 2 ^ 103 < 2 ^ 21 := by
    have : V / 2 ^ (64 * n - 40) < 2 ^ 60 := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 64 * n - 40 + 60 = 64 * n + 20 by omega]; exact lv
    omega
  generalize V / 2 ^ (64 * n - 40) * 0xb8aa3b295c17f0bb / 2 ^ 103 = q at *
  have hp := u.pos
  have tl : (tableLF n : K) * 2 ^ 64 = val h (logTwoFixed / 2 ^ (4608 - 64 * n)) := by
    unfold tableLF val
    rw [Semiring.mul_assoc]
    congr 1
    rw [unit_is u, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
  have cutoff : ∀ M : Nat, val h (M / 2 ^ 64) * 2 ^ 64 ≤ val h M ∧ val h M ≤ (val h (M / 2 ^ 64) + h) * 2 ^ 64 := by
    intro M
    have a := val_mono u (Nat.div_mul_le_self M (2 ^ 64))
    have b := val_mono u (show M ≤ (M / 2 ^ 64 + 1) * 2 ^ 64 by omega)
    rw [val_mul, cast_nat_pow] at a b
    rw [val_add, val_one] at b
    exact ⟨a, b⟩
  generalize logTwoFixed / 2 ^ (4608 - 64 * n) = L at *
  have p := pow_pos (K := K) 64
  have c1 := cutoff (q * L)
  rw [Nat.mul_comm q L, val_mul, ← tl] at c1
  have c2 := cutoff L
  rw [← tl] at c2
  rw [Nat.mul_comm q L] at r
  generalize L * q / 2 ^ 64 = H at *
  generalize L / 2 ^ 64 = l0 at *
  have c1 : val h H ≤ ((q : Int) : K) * tableLF n ∧ ((q : Int) : K) * tableLF n ≤ val h H + h := by
    constructor <;> apply le_of_mul p <;> grind
  have c2 : val h l0 ≤ tableLF n ∧ tableLF n ≤ val h l0 + h := by
    constructor <;> apply le_of_mul p
    · exact c2.1
    · exact c2.2
  split at r
  · next g =>
    have hv : val h V = val h H + val h (V - H) := by rw [← val_add]; congr 1; omega
    split at r
    · next ng =>
      split at r
      · next g2 =>
        cases r
        have hl : val h l0 = val h (V - H) + val h (l0 - (V - H)) := by rw [← val_add]; congr 1; omega
        refine ⟨by omega, ?_⟩
        rw [ng, Ring.intCast_sub, Ring.intCast_neg, Ring.intCast_one]
        simp only [ite_true]
        constructor <;> grind
      · cases r
    · next ng =>
      cases r
      refine ⟨by omega, ?_⟩
      simp only [ng]
      constructor <;> grind
  · cases r

/-! ### e^x -/

theorem limbs_right {p : Int} (l : p ≤ 4500) : 4 ≤ limbsFor p ∧ limbsFor p ≤ 72 := by unfold limbsFor; omega

theorem middleF_near {e : K → K} (he : IsExp e) {x z : Ball} {p : Int} (r : middleF x p = some z) :
    Holds (e ((x.m : K) * 2 ^ x.e)) z := by
  unfold middleF at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, p1, m0, -, lx⟩ := g
  obtain ⟨n4, n72⟩ := limbs_right p1
  dsimp only at r
  generalize limbsFor p = n at *
  have u := unit_of (K := K) (n := 64 * n) (by omega)
  have ho := unit_is u
  generalize (2 : K) ^ (-((64 * n : Nat)) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  split at r
  case h_2 => cases r
  next t k hr =>
  split at r
  case isFalse => cases r
  next ht =>
  cases r
  have l1 : 1 ≤ len x.m.natAbs := by unfold len; split <;> omega
  have lv : shift x.m.natAbs (x.e + (64 * n : Nat)) < 2 ^ (64 * n + 20) := by
    have l := lt_len x.m.natAbs
    unfold shift
    split
    · have : x.m.natAbs * 2 ^ (x.e + (64 * n : Nat)).toNat < 2 ^ (len x.m.natAbs).toNat * 2 ^ (x.e + (64 * n : Nat)).toNat :=
        Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    · next neg =>
      refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l ?_)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have sn := shift_near (K := K) x.m.natAbs (x.e + (64 * n : Nat))
  generalize shift x.m.natAbs (x.e + (64 * n : Nat)) = V at *
  obtain ⟨kl, d1, d2⟩ := reducedF_near n4 u lv hr
  obtain ⟨p12, p3, p4⟩ := partF_near he n4 n72 u ht
  obtain ⟨z1, z2⟩ := powers_near he u (table_logF he n72 u) k kl
  -- the middle, and what the reduction left of it
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + (64 * n : Nat)) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, Field.zpow_natCast 2 (64 * n)]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sn.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sn.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  have vv : ((V : Int) : K) * h = val h V := rfl
  rw [vv] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have dd : ∃ d : K, (x.m : K) * 2 ^ x.e = (k : K) * tableLF n + val h t + d ∧ -(3 * h) ≤ d ∧ d ≤ 3 * h := by
    refine ⟨(x.m : K) * 2 ^ x.e - ((k : K) * tableLF n + val h t), by grind, ?_⟩
    by_cases n : x.m < 0
    · simp only [n, decide_true, ite_true] at d1 d2
      rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg] at s1 s2
      constructor <;> grind
    · simp only [n, decide_false] at d1 d2
      rw [show (x.m.natAbs : Int) = x.m by omega] at s1 s2
      constructor <;> grind
  obtain ⟨d, xd, e1, e2⟩ := dd
  have ed := exp_small he e1 e2 (by grind)
  rw [xd, he.add, he.add]
  clear xd e1 e2 s1 s2 ax vv sn d1 d2 hr
  have q := zpow_pos (K := K) k
  unfold Holds
  dsimp only
  have w : ∀ i : Int, (i : K) * 2 ^ (k + 3 - (64 * n : Nat)) = 2 ^ k * (8 * ((i : K) * h)) := by
    intro i
    rw [show k + 3 - ((64 * n : Nat) : Int) = k + ((3 : Nat) : Int) + -((64 * n : Nat) : Int) by omega, Field.zpow_add two_ne, Field.zpow_add two_ne, ← unit_is u,
      Field.zpow_natCast 2 3]
    grind
  rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((64 : Nat) : Int) : K) = 64 from Ring.intCast_ofNat 64]
  have vp : ((expPartF n t : Int) : K) * h = val h (expPartF n t) := rfl
  rw [show (((expPartF n t : Int) : K) - 64) * h = val h (expPartF n t) - 64 * h by rw [← vp]; grind,
    show (((expPartF n t : Int) : K) + 64) * h = val h (expPartF n t) + 64 * h by rw [← vp]; grind]
  generalize val h (expPartF n t) = P at *
  generalize e (val h t) = E at *
  generalize e d = D at *
  generalize e ((k : K) * tableLF n) = Z at *
  generalize (2 : K) ^ k = Q at *
  unfold Near at p12
  clear ho o
  -- Z E D near Q E
  have m1 := OrderedRing.mul_le_mul_of_nonneg_right p4 (Std.le_of_lt hp)
  have m2 := OrderedRing.mul_nonneg p3 (Std.le_of_lt hp)
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right hs m2
  have m4 := OrderedRing.mul_nonneg m2 (Std.le_of_lt hp)
  have ED1 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - 6 * h ≤ D by grind) p3
  have ED2 := OrderedRing.mul_le_mul_of_nonneg_left (show D ≤ 1 + 6 * h by grind) p3
  have ED0 := OrderedRing.mul_nonneg p3 (show 0 ≤ D by grind)
  have hED := OrderedRing.mul_le_mul_of_nonneg_right ED2 (Std.le_of_lt hp)
  rw [Semiring.mul_assoc Z E D]
  have a := OrderedRing.mul_le_mul_of_nonneg_right z1 ED0
  have b := OrderedRing.mul_le_mul_of_nonneg_right z2 ED0
  rw [Semiring.mul_assoc] at a b
  constructor
  · refine Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q)) a
    grind
  · refine Std.le_trans b (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q))
    grind

theorem any_near {e : K → K} (he : IsExp e) {x z : Ball} {p : Int} (r : anyMiddle x p = some z) : Holds (e ((x.m : K) * 2 ^ x.e)) z := by
  unfold anyMiddle at r
  split at r
  · next y hy => cases r; exact middle_near he hy
  · split at r
    · next y hy => cases r; exact middle256_near he hy
    · exact middleF_near he r

/-- If x is in the ball a, and `exp` of a gives a ball, then e^x is in it. -/
theorem exp_sound {e : K → K} (he : IsExp e) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : exp a p = .ok c) :
    Holds (e x) c := by
  unfold exp at r
  split at r
  · next z hz =>
    split at r
    · cases r
    next r1 =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    obtain ⟨d, hd, r⟩ := bind_ok r
    exact rest_sound he r1 hx (round_sound (any_near he hz) hy) hd r
  · exact expLong_sound he hp hx r

end

/-! ### n + 1 limbs are enough -/

/-- The state before the k-th term is added: a is below c times the number 1, or 2 at the end, and c has at most 62 bits. -/
def HasRoom (n k : Nat) (a : Int) (c : Nat) : Prop := 1 ≤ c ∧ c < 2 ^ 62 ∧ a.natAbs ≤ c * ((if k = 0 then 2 else 1) * 2 ^ (64 * n))

theorem power_fits {W y : Nat} (hy : y ≤ 2 ^ W) (i : Nat) : power W y i ≤ 2 ^ W := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    unfold power
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih hy)

theorem withTerm_fits {n q m y k : Nat} {s : Int} (hs : s = 1 ∨ s = -1) (hy : y ≤ 2 ^ (64 * n)) {a : Int} {c : Nat} (f : HasRoom n k a c) :
    (withTerm n q m y s k a c).natAbs ≤ c * (((if k = 0 then 2 else 1) + 1) * 2 ^ (64 * n)) := by
  obtain ⟨-, -, f⟩ := f
  unfold withTerm
  dsimp only
  have p := Nat.le_trans (Nat.div_mul_le_self (power (64 * n) y (k % m)) (lowFor n q m (k / m))) (power_fits hy (k % m))
  generalize power (64 * n) y (k % m) / lowFor n q m (k / m) * lowFor n q m (k / m) = P at *
  have p := Nat.mul_le_mul_left c p
  have e : (s ^ k * ((c : Int) * (P : Int))).natAbs = c * P := by
    have : (s ^ k).natAbs = 1 := by
      rw [Int.natAbs_pow]; rcases hs with rfl | rfl <;> simp
    rw [Int.natAbs_mul, this, Nat.one_mul, Int.natAbs_mul]; rfl
  have := Int.natAbs_add_le a (s ^ k * ((c : Int) * (P : Int)))
  rw [e] at this
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

/-- With the k-th term too a has at most n + 1 limbs. -/
theorem loop_fits {n q m y k : Nat} {s : Int} (hs : s = 1 ∨ s = -1) (hy : y ≤ 2 ^ (64 * n)) {a : Int} {c : Nat} (f : HasRoom n k a c) :
    (withTerm n q m y s k a c).natAbs < 2 ^ (64 * (n + 1)) := by
  refine Nat.lt_of_le_of_lt (withTerm_fits hs hy f) ?_
  have b := Nat.two_pow_pos (64 * n)
  rw [show 64 * (n + 1) = 64 + 64 * n by omega, Nat.pow_add, ← Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ b
  have := f.2.1
  split <;> omega

theorem tdiv_abs (a : Int) (d : Nat) : (a.tdiv d).natAbs = a.natAbs / d := by rw [Int.natAbs_tdiv]; rfl

/-- And so it goes on. -/
theorem turn_fits {f : Nat → Nat} {n q m y k : Nat} {s : Int} (hs : s = 1 ∨ s = -1) (hy : y ≤ 2 ^ (64 * n)) (f1 : 1 ≤ f 1) (f2 : ∀ j, 2 ≤ j → 2 ≤ f j)
    (fs : f (k + 1) < 2 ^ 62) {a : Int} {c : Nat} (st : HasRoom n (k + 1) a c) :
    let d := divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c
    HasRoom n k (if (k + 1) % m = 0 then timesPower (64 * n) (lowFor n q m (k / m)) (power (64 * n) y m) d.1 else d.1) d.2 := by
  have w := withTerm_fits (q := q) (m := m) hs hy st
  obtain ⟨c1, c2, -⟩ := st
  rw [ite_eq_right (show ¬ k + 1 = 0 by omega)] at w
  dsimp only
  have d : HasRoom n k (divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c).1
      (divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c).2 := by
    generalize withTerm n q m y s (k + 1) a c = v at *
    have Lp : 0 < lowFor n q m ((k + 1) / m) := Nat.two_pow_pos _
    generalize lowFor n q m ((k + 1) / m) = L at *
    -- the factor makes room for the next term, but for the last
    have g : 1 ≤ f (k + 1) ∧ 2 ≤ f (k + 1) * (if k = 0 then 2 else 1) := by
      by_cases k0 : k = 0
      · subst k0; have : 1 ≤ f (0 + 1) := f1; rw [ite_eq_left rfl]; omega
      · have := f2 (k + 1) (by omega); rw [ite_eq_right k0]; omega
    generalize f (k + 1) = G at *
    unfold HasRoom
    generalize (if k = 0 then 2 else 1) = z at *
    unfold divided
    split
    · refine ⟨g.1, fs, ?_⟩
      dsimp only
      rw [Int.natAbs_mul, tdiv_abs, Int.natAbs_natCast, Nat.mul_comm L c, ← Nat.div_div_eq_div_mul]
      refine Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.div_le_of_le_mul (Nat.le_trans w (Nat.mul_le_mul_left c ?_)))
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ g.2
    · refine ⟨Nat.mul_pos c1 g.1, by dsimp only; omega, Nat.le_trans w ?_⟩
      dsimp only
      rw [Nat.mul_assoc, ← Nat.mul_assoc G]
      exact Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ g.2)
  split
  · refine ⟨d.1, d.2.1, Nat.le_trans ?_ d.2.2⟩
    generalize (divided (lowFor n q m ((k + 1) / m)) (f (k + 1)) (withTerm n q m y s (k + 1) a c) c).1 = v
    have p := power_fits hy m
    have Kd : ∃ l, l ≤ 64 * n ∧ lowFor n q m (k / m) = 2 ^ l := ⟨_, by omega, rfl⟩
    obtain ⟨l, hl, e⟩ := Kd
    rw [e]
    unfold timesPower
    rw [Nat.pow_div hl (by decide), Int.natAbs_mul, tdiv_abs, Int.natAbs_mul, tdiv_abs, Int.natAbs_natCast, Int.natAbs_natCast]
    have q1 : power (64 * n) y m / 2 ^ l ≤ 2 ^ (64 * n - l) := by
      rw [← Nat.pow_div hl (by decide)]; exact Nat.div_le_div_right p
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_le_of_le_mul (n := v.natAbs / 2 ^ l) ?_)) (Nat.div_mul_le_self _ _)
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ q1
  · exact d

theorem start_fits (n k : Nat) : HasRoom n k 0 1 := ⟨Nat.le_refl _, by decide, Nat.zero_le _⟩

end Edoxa.Ball
