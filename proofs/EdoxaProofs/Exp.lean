/-
`exp` of `precise` (lib/precise_reals.edoxa: exp, exp_pieces, first_piece, terms, series, split, squared).

The middle m of the ball is divided by 2^S, and what is left is cut into pieces r = h / 2^b of growing length. e^r is a sum of the series, computed
with whole numbers by binary splitting; the product of all these is squared S times.

* `split_spec`      binary splitting gives the sum of the terms, exactly
* `terms_spec`, `prod_le`   with the number of terms taken, the last one is at most 2^-w
* `series_near`     what is missing after n terms is no more than the last one, for abs x <= 1
* `pieces_sound`    the product over the pieces
* `expLong_sound`   **if x is in the ball a, and `expLong` of a gives a ball, then e^x is in it**

The theorems hold in every ordered field with a function e for which `IsExp` holds: e (x + y) = e x * e y, and for abs x <= 1 the sums 1 + x + x^2/2! + ...
come as close to e x as one likes. That the real numbers have one is well known, and not shown here. `Compare.lean` compares `exp` with the library.
-/
import EdoxaProofs.Loop
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- `terms`: the number of terms, for a series whose k-th term is at most 2^-q / f k of the one before. The library goes on until
`w ≤ q * i + l1`; the other two cases never are the first to hold (l1 is not negative, and q is positive), and only show Lean that it ends. -/
def terms (f : Nat → Nat) (q w : Int) (i : Nat) (l : Int) : Nat :=
  let l1 := l + len (f i) - 1
  if w ≤ q * i + l1 ∨ w ≤ q * i ∨ q ≤ 0 then i else terms f q w (i + 1) l1
termination_by (w - q * i).toNat
decreasing_by
  rw [Int.natCast_add, Int.mul_add]; omega

/-- `split`, for the terms a+1 to a+n: P, Q and T. With `last`, P is not computed. -/
def split (f : Nat → Nat) (h : Int) (b : Nat) (last : Bool) (a n : Nat) : Int × Int × Int :=
  if n ≤ 1 then (h, f (a + 1), h)
  else
    let k := n / 2
    let u := split f h b false a k
    let v := split f h b last (a + k) (n - k)
    (if last then 0 else u.1 * v.1, u.2.1 * v.2.1, u.2.2 * v.2.1 * 2 ^ (b * (n - k)) + u.1 * v.2.2)
termination_by n

/-- `series`: 1 + t1 + ... + tn +- 2^-w, for terms with the ratios h / (2^b f k); q is the precision. -/
def series (f : Nat → Nat) (h : Int) (b n : Nat) (w q : Int) : Result Ball := do
  let u := split f h b true 0 n
  let v ← div { m := u.2.2, r := 0, e := -((b * n : Nat) : Int) } (lit u.2.1) q
  add (← add (lit 1) v q) { m := 0, r := 1, e := -w } q

/-- z e^(g h / 2^b). -/
def piece (g : Int) (h b w : Nat) (z : Ball) : Result Ball :=
  if h = 0 then .ok z else do
    let s ← series (fun k => k) (g * h) b (terms (fun k => k) (b - len h) w 1 0) w w
    mul z s w

/-- `exp_pieces`: z e^(g y / 2^w), where y / 2^w < 2^-a. -/
def expPieces (y : Nat) (g : Int) (a w : Nat) (z : Ball) : Result Ball :=
  if y = 0 then .ok z
  else
    let b := Min.min w (Max.max (a + 8) (3 * a))
    let h := y / 2 ^ (w - b)
    do
      let z1 ← piece g h b w z
      expPieces (y - h * 2 ^ (w - b)) g b w z1
termination_by if y = 0 then 0 else w - a + 1
decreasing_by
  rename_i y0
  rw [ite_eq_right y0]
  split
  · omega
  · next n =>
    have : a < w := by
      apply Classical.byContradiction
      intro c
      apply n
      rw [show w - Min.min w (Max.max (a + 8) (3 * a)) = 0 by omega]
      simp
    omega

def squared (s : Nat) (x : Ball) (w : Int) : Result Ball :=
  match s with
  | 0 => .ok x
  | s + 1 => do squared s (← mul x x w) w

/-- `shift`, for m >= 0. -/
def shift (m : Nat) (k : Int) : Nat := if 0 ≤ k then m * 2 ^ k.toNat else m / 2 ^ (-k).toNat

/-- e^x for the middle of the ball. -/
def expMiddle (x : Ball) (p : Int) : Result Ball :=
  if x.m = 0 then .ok (lit 1)
  else
    let b := len x.m.natAbs + x.e
    let s := Max.max 0 (b + 16)
    let w := (p + s + 2 * len p.toNat + 8).toNat
    do
      let y ← expPieces (shift x.m.natAbs (x.e - s + w)) (if x.m < 0 then -1 else 1) (s - b).toNat w (lit 1)
      squared s.toNat (← add y (← mul y { m := 0, r := 1, e := 1 - (w : Int) } w) w) w

/-- e^d for the distance d from the middle. -/
def expRest (x : Ball) (p : Int) : Result Ball :=
  if x.r = 0 then .ok (lit 1) else add (lit 1) { m := 0, r := x.r, e := x.e + 1 } p

/-- `exp` for any number of bits. For few of them Quick.lean has another way to the middle. -/
def expLong (x : Ball) (p : Int) : Result Ball :=
  if 0 < len x.r + x.e then .error .tooFew
  else if 61 < len x.m.natAbs + x.e then .error .tooLarge
  else do
    let z ← expMiddle x p
    let c ← expRest x p
    mul z c p

/-! ### Series -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- q (a+1) ... q (a+n) -/
def prod (q : Nat → K) (a : Nat) : Nat → K
  | 0 => 1
  | n + 1 => prod q a n * q (a + n + 1)

/-- q (a+1) + q (a+1) q (a+2) + ..., n terms -/
def sum (q : Nat → K) (a : Nat) : Nat → K
  | 0 => 0
  | n + 1 => sum q a n + prod q a (n + 1)

theorem prod_add (q : Nat → K) (a n m : Nat) : prod q a (n + m) = prod q a n * prod q (a + n) m := by
  induction m with
  | zero => simp only [Nat.add_zero, prod]; grind
  | succ m ih => rw [← Nat.add_assoc]; simp only [prod]; rw [ih, Nat.add_assoc a n m]; grind

theorem sum_add (q : Nat → K) (a n m : Nat) : sum q a (n + m) = sum q a n + prod q a n * sum q (a + n) m := by
  induction m with
  | zero => simp only [Nat.add_zero, sum]; grind
  | succ m ih => rw [← Nat.add_assoc]; simp only [sum]; rw [ih, Nat.add_assoc n m 1, prod_add]; grind

/-- If each term is at most half of the one before, the rest of the series is at most the last term taken. -/
theorem sum_le_one {q : Nat → K} (m : Nat) : ∀ {a : Nat}, (∀ j, a < j → -(1 / 2) ≤ q j ∧ q j ≤ 1 / 2) →
    -1 ≤ sum q a m ∧ sum q a m ≤ 1 := by
  induction m with
  | zero => intro a _; simp only [sum]; grind
  | succ m ih =>
    intro a h
    have i := ih (a := a + 1) fun j hj => h j (by omega)
    have h1 := h (a + 1) (by omega)
    rw [Nat.add_comm m 1, sum_add]
    simp only [sum, prod, Nat.add_zero]
    have b := mul_bound (a := q (a + 1)) (b := 1 + sum q (a + 1) m) (A := 1 / 2) (B := 2) h1.1 h1.2 (by grind) (by grind)
    grind

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

/-- The ratio of a term to the one before. -/
def ratio (f : Nat → Nat) (h : Int) (b : Nat) (j : Nat) : K := (h : K) / (2 ^ b * (((f j : Nat) : Int) : K))

theorem split_spec {f : Nat → Nat} (hf : ∀ j, 0 < j → 0 < f j) (h : Int) (b : Nat) (last : Bool) (a n : Nat) (hn : 1 ≤ n) :
    let r := split f h b last a n
    let d : K := 2 ^ (b * n) * (r.2.1 : K)
    0 < (r.2.1 : K) ∧ (r.2.2 : K) = sum (ratio f h b) a n * d ∧ (last = false → (r.1 : K) = prod (ratio f h b) a n * d) := by
  induction n using Nat.strongRecOn generalizing a last with
  | ind n ih =>
    unfold split
    by_cases n1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      have p : (0 : K) < (((f (a + 1) : Nat) : Int) : K) := by
        have := lt_cast (K := K) (show (0 : Int) < (f (a + 1) : Nat) by exact_mod_cast hf (a + 1) (by omega))
        rwa [Ring.intCast_zero] at this
      have p2 := pow_pos (K := K) b
      have e : (h : K) = ratio f h b (a + 1) * (2 ^ b * (((f (a + 1) : Nat) : Int) : K)) := by
        unfold ratio; rw [Field.div_mul_cancel]; have := mul_pos p2 p; grind
      simp only [ite_true, Nat.le_refl, Nat.mul_one, sum, prod, Nat.add_zero]
      exact ⟨p, by rw [← Nat.add_zero (a + 1)] at *; grind, fun _ => by grind⟩
    · rw [ite_eq_right n1]
      obtain ⟨u1, u2, u3⟩ := ih (n / 2) (by omega) false a (by omega)
      obtain ⟨v1, v2, v3⟩ := ih (n - n / 2) (by omega) last (a + n / 2) (by omega)
      have u3 := u3 rfl
      dsimp only at *
      have en : n = n / 2 + (n - n / 2) := by omega
      have pw : (2 : K) ^ (b * n) = 2 ^ (b * (n / 2)) * 2 ^ (b * (n - n / 2)) := by
        rw [← Semiring.pow_add, ← Nat.mul_add, ← en]
      have sn := sum_add (ratio (K := K) f h b) a (n / 2) (n - n / 2)
      have pn := prod_add (ratio (K := K) f h b) a (n / 2) (n - n / 2)
      rw [← en] at sn pn
      refine ⟨?_, ?_, ?_⟩
      · rw [Ring.intCast_mul]; exact mul_pos u1 v1
      · rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, cast_pow, sn, pw, u2, v2, u3]
        grind
      · intro l
        subst l
        simp only [Bool.false_eq_true, ite_false]
        rw [Ring.intCast_mul, Ring.intCast_mul, pn, pw, u3, v3 rfl]
        grind

/-- A small number, for a ball around 0. -/
theorem holds_zero {d : K} {r : Nat} {e : Int} (l : -(((r : Int) : K) * 2 ^ e) ≤ d) (u : d ≤ ((r : Int) : K) * 2 ^ e) :
    Holds d { m := 0, r := r, e := e } := by
  unfold Holds
  dsimp only
  rw [Int.zero_sub, Int.zero_add, Ring.intCast_neg]
  constructor <;> grind

theorem point {n e : Int} : Holds ((n : K) * 2 ^ e) { m := n, r := 0, e := e } := by
  unfold Holds
  simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero]
  exact ⟨Std.IsPreorder.le_refl _, Std.IsPreorder.le_refl _⟩

theorem intCast_one : ((1 : Int) : K) = 1 := Ring.intCast_one

theorem unit_ball {d : K} {e : Int} (l : -(2 ^ e : K) ≤ d) (u : d ≤ (2 ^ e : K)) : Holds d { m := 0, r := 1, e := e } := by
  have o : (((1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  apply holds_zero <;> rw [o] <;> grind

theorem series_sound {f : Nat → Nat} (hf : ∀ j, 0 < j → 0 < f j) {h : Int} {b n : Nat} (hn : 1 ≤ n) {w p : Int} {x : K}
    (l : -(2 ^ (-w) : K) ≤ x - (1 + sum (ratio f h b) 0 n)) (u : x - (1 + sum (ratio f h b) 0 n) ≤ (2 ^ (-w) : K))
    {c : Ball} (r : series f h b n w p = .ok c) : Holds x c := by
  obtain ⟨s1, s2, _⟩ := split_spec (K := K) hf h b true 0 n hn
  unfold series at r
  dsimp only at s1 s2 r
  generalize split f h b true 0 n = z at *
  obtain ⟨q, hq, r⟩ := bind_ok r
  obtain ⟨a, ha, r⟩ := bind_ok r
  have ht : Holds ((z.2.2 : K) * 2 ^ (-((b * n : Nat) : Int))) { m := z.2.2, r := 0, e := -((b * n : Nat) : Int) } := by
    unfold Holds
    simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero]
    exact ⟨Std.IsPreorder.le_refl _, Std.IsPreorder.le_refl _⟩
  have hq := (div_sound ht (lit_sound z.2.1) hq).2
  have e : (z.2.2 : K) * 2 ^ (-((b * n : Nat) : Int)) / (z.2.1 : K) = sum (ratio f h b) 0 n := by
    have p := pow_pos (K := K) (b * n)
    rw [s2, Field.zpow_neg_natCast]
    generalize (2 : K) ^ (b * n) = P at *
    grind
  rw [e] at hq
  have ha := add_sound (lit_sound 1) hq ha
  rw [Ring.intCast_one] at ha
  have := add_sound ha (unit_ball l u) r
  rwa [show 1 + sum (ratio (K := K) f h b) 0 n + (x - (1 + sum (ratio f h b) 0 n)) = x by grind] at this

/-! ### How many terms -/

def lens (f : Nat → Nat) : Nat → Int
  | 0 => 0
  | n + 1 => lens f n + len (f (n + 1)) - 1

theorem terms_spec {f : Nat → Nat} (hf : ∀ j, 0 < j → 0 < f j) {q w : Int} (hq : 1 ≤ q) (i : Nat) (hi : 1 ≤ i) (l : Int)
    (e : l = lens f (i - 1)) (l0 : 0 ≤ l) : 1 ≤ terms f q w i l ∧ w ≤ q * (terms f q w i l) + lens f (terms f q w i l) := by
  have e1 : l + len (f i) - 1 = lens f i := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    subst e; rfl
  have l1 := (len_le (hf i hi)).2
  unfold terms
  dsimp only
  split
  · next c =>
    refine ⟨hi, ?_⟩
    rw [e1] at c
    omega
  · next c => exact terms_spec hf hq (i + 1) (by omega) _ (by rw [e1]; rfl) (by omega)
termination_by (w - q * i).toNat
decreasing_by
  rw [Int.natCast_add, Int.mul_add]; omega

/-- |h / 2^b| is at most 2^-q, if h has b - q bits. -/
theorem ratio_le {f : Nat → Nat} {j : Nat} (hj : 0 < f j) (h : Int) (b : Nat) :
    -(2 ^ (len h.natAbs - b - (len (f j) - 1)) : K) ≤ ratio f h b j ∧ ratio (K := K) f h b j ≤ 2 ^ (len h.natAbs - b - (len (f j) - 1)) := by
  have a := lt_len h.natAbs
  have a0 := len_nonneg h.natAbs
  have c := len_le hj
  have hb := natAbs_bounds (K := K) h
  have a' := le_cast (K := K) (show ((h.natAbs : Nat) : Int) ≤ (2 : Int) ^ (len h.natAbs).toNat by exact_mod_cast Nat.le_of_lt a)
  have c' := le_cast (K := K) (show (2 : Int) ^ (len (f j) - 1).toNat ≤ ((f j : Nat) : Int) by exact_mod_cast c.1)
  rw [cast_pow] at a' c'
  rw [show len h.natAbs - b - (len (f j) - 1) = ((len h.natAbs).toNat : Int) + (-(b : Int) + -(((len (f j) - 1).toNat : Nat) : Int)) by omega,
    Field.zpow_add two_ne, Field.zpow_add two_ne, Field.zpow_natCast, Field.zpow_neg_natCast, Field.zpow_neg_natCast]
  have pb := pow_pos (K := K) b
  have pc := pow_pos (K := K) (len (f j) - 1).toNat
  have pa := pow_pos (K := K) (len h.natAbs).toNat
  unfold ratio
  generalize (2 : K) ^ (len h.natAbs).toNat = A at *
  generalize (2 : K) ^ (len (f j) - 1).toNat = C at *
  generalize (2 : K) ^ b = B at *
  generalize (((f j : Nat) : Int) : K) = F at *
  generalize ((h.natAbs : Int) : K) = H at *
  have pf : 0 < F := by grind
  have i1 : 0 < B⁻¹ := Field.IsOrdered.inv_pos_iff.mpr pb
  have i2 : 0 < F⁻¹ := Field.IsOrdered.inv_pos_iff.mpr pf
  have i3 : 0 < C⁻¹ := Field.IsOrdered.inv_pos_iff.mpr pc
  have i4 : F⁻¹ ≤ C⁻¹ := by
    have := OrderedRing.mul_le_mul_of_nonneg_right c' (Std.le_of_lt (mul_pos i2 i3))
    have x1 : C * (F⁻¹ * C⁻¹) = F⁻¹ := by grind
    have x2 : F * (F⁻¹ * C⁻¹) = C⁻¹ := by grind
    rwa [x1, x2] at this
  have e : (h : K) / (B * F) = (h : K) * B⁻¹ * F⁻¹ := by rw [Field.div_eq_mul_inv, Field.inv_mul]; grind
  rw [e]
  have m1 := mul_bound (a := (h : K)) (b := B⁻¹) (A := A) (B := B⁻¹) (by grind) (by grind) (by grind) (by grind)
  have m2 := mul_bound (B := C⁻¹) m1.1 m1.2 (show -C⁻¹ ≤ F⁻¹ by grind) i4
  constructor <;> grind

theorem prod_le {f : Nat → Nat} (hf : ∀ j, 0 < j → 0 < f j) (h : Int) (b n : Nat) :
    -(2 ^ (-((b - len h.natAbs) * n + lens f n)) : K) ≤ prod (ratio f h b) 0 n ∧
      prod (ratio (K := K) f h b) 0 n ≤ 2 ^ (-((b - len h.natAbs) * n + lens f n)) := by
  induction n with
  | zero => simp only [prod, lens, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.neg_zero, Field.zpow_zero]; grind
  | succ n ih =>
    have r := ratio_le (K := K) (hf (n + 1) (by omega)) h b
    have m := mul_bound ih.1 ih.2 r.1 r.2
    rw [← Field.zpow_add two_ne] at m
    simp only [prod, lens, Nat.zero_add]
    rw [show -((b - len h.natAbs) * ((n + 1 : Nat) : Int) + (lens f n + len (f (n + 1)) - 1)) =
      -((b - len h.natAbs) * n + lens f n) + (len h.natAbs - b - (len (f (n + 1)) - 1)) by
        rw [Int.natCast_add, Int.mul_add]; omega]
    exact m

theorem zpow_mono {a b : Int} (h : a ≤ b) : (2 ^ a : K) ≤ 2 ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [Field.zpow_add two_ne, Field.zpow_natCast]
  have o : (1 : K) ≤ 2 ^ k := by
    have := le_cast (K := K) (show (1 : Int) ≤ 2 ^ k from Int.add_one_le_of_lt (Int.pow_pos (by decide)))
    rwa [cast_pow, Ring.intCast_one] at this
  have := OrderedRing.mul_le_mul_of_nonneg_left o (Std.le_of_lt (zpow_pos (K := K) a))
  grind

/-! ### The exponential function -/

/-- What is assumed of e^x: the sum becomes a product, and for abs x <= 1 the sums 1 + x + x^2/2! + ... + x^n/n! come as close to
it as one likes. -/
structure IsExp (e : K → K) : Prop where
  add : ∀ x y, e (x + y) = e x * e y
  lim : ∀ x, -1 ≤ x → x ≤ 1 → ∀ ε, 0 < ε → ∃ n0, ∀ n, n0 ≤ n →
    -ε ≤ e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ∧ e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ≤ ε

theorem half {x : K} (l : -1 ≤ x) (u : x ≤ 1) {j : Nat} (hj : 2 ≤ j) : -(1 / 2) ≤ x / ((j : Int) : K) ∧ x / ((j : Int) : K) ≤ 1 / 2 := by
  have c := le_cast (K := K) (show (2 : Int) ≤ (j : Int) by omega)
  rw [show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c
  generalize ((j : Int) : K) = J at *
  have p : 0 < J := by grind
  have e : x = x / J * J := by rw [Field.div_mul_cancel]; grind
  constructor <;> apply le_of_mul p <;> rw [← e] <;> grind

/-- After n terms, what is missing is no more than the last one. -/
theorem series_near {e : K → K} (he : IsExp e) {x : K} (l : -1 ≤ x) (u : x ≤ 1) {n : Nat} (hn : 1 ≤ n) {t : K}
    (tl : -t ≤ prod (fun j => x / ((j : Int) : K)) 0 n) (tu : prod (fun j => x / ((j : Int) : K)) 0 n ≤ t) :
    -t ≤ e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ∧ e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ≤ t := by
  have near : ∀ ε, 0 < ε → -(t + ε) ≤ e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ∧
      e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) ≤ t + ε := by
    intro ε h
    obtain ⟨n0, hl⟩ := he.lim x l u ε h
    have a := hl (n + n0) (by omega)
    rw [sum_add] at a
    have o := sum_le_one (q := fun j => x / ((j : Int) : K)) n0 (a := 0 + n) fun j hj => half l u (by omega)
    have m := mul_bound tl tu o.1 o.2
    constructor <;> grind
  generalize e x - (1 + sum (fun j => x / ((j : Int) : K)) 0 n) = d at *
  constructor
  · apply Classical.byContradiction
    intro c
    have := (near ((-t - d) / 2) (by grind)).1
    grind
  · apply Classical.byContradiction
    intro c
    have := (near ((d - t) / 2) (by grind)).2
    grind

theorem exp_small {e : K → K} (he : IsExp e) {d t : K} (l : -t ≤ d) (u : d ≤ t) (t1 : t ≤ 1) :
    -(2 * t) ≤ e d - 1 ∧ e d - 1 ≤ 2 * t := by
  have o : (((0 + 0 + 1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  have p : prod (fun j => d / ((j : Int) : K)) 0 1 = d := by simp only [prod]; rw [o]; grind
  have q : sum (fun j => d / ((j : Int) : K)) 0 1 = d := by simp only [sum]; rw [p]; grind
  have := series_near he (x := d) (n := 1) (t := t) (by grind) (by grind) (by omega) (by rw [p]; exact l) (by rw [p]; exact u)
  rw [q] at this
  constructor <;> grind

theorem exp_zero {e : K → K} (he : IsExp e) : e 0 = 1 := by
  have := exp_small he (d := 0) (t := 0) (by grind) (by grind) (by grind)
  grind

theorem ratio_id (h : Int) (b : Nat) : ratio (K := K) (fun k => k) h b = fun j : Nat => ((h : K) * 2 ^ (-(b : Int))) / ((j : Int) : K) := by
  funext j
  unfold ratio
  rw [Field.zpow_neg_natCast, ← Field.div_div_left, Field.div_eq_mul_inv (h : K)]

/-- e^x for a piece x = g h / 2^b, with h of at most b - 1 bits. -/
theorem piece_sound {e : K → K} (he : IsExp e) {g : Int} (hg : g = 1 ∨ g = -1) {h b w : Nat} (hq : 1 ≤ (b : Int) - len h)
    {c : Ball} (r : series (fun k => k) (g * h) b (terms (fun k => k) (b - len h) w 1 0) w w = .ok c) :
    Holds (e (((g * h : Int) : K) * 2 ^ (-(b : Int)))) c := by
  have pos : ∀ j, 0 < j → 0 < (fun k : Nat => k) j := fun j hj => hj
  have na : (g * (h : Int)).natAbs = h := by rcases hg with rfl | rfl <;> omega
  obtain ⟨n1, nw⟩ := terms_spec (w := (w : Int)) pos hq 1 (by omega) 0 rfl (by omega)
  generalize terms (fun k => k) (b - len h) w 1 0 = n at *
  have p := prod_le (K := K) pos (g * h) b n
  rw [na] at p
  have m := zpow_mono (K := K) (show -(((b : Int) - len h) * n + lens (fun k => k) n) ≤ -(w : Int) by omega)
  have x1 : -1 ≤ ((g * h : Int) : K) * 2 ^ (-(b : Int)) ∧ ((g * h : Int) : K) * 2 ^ (-(b : Int)) ≤ 1 := by
    have r1 := ratio_le (K := K) (f := fun k => k) (j := 1) (by omega) (g * h) b
    have z := zpow_mono (K := K) (show len h - b - (len 1 - 1) ≤ 0 by have : len 1 = 1 := (by decide); omega)
    rw [Field.zpow_zero] at z
    rw [ratio_id, na] at r1
    dsimp only at r1
    rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one, show ((g * h : Int) : K) * 2 ^ (-(b : Int)) / 1 = ((g * h : Int) : K) * 2 ^ (-(b : Int)) by grind] at r1
    constructor <;> grind
  rw [ratio_id] at p
  have s := series_near he x1.1 x1.2 n1 (t := 2 ^ (-(w : Int))) (by grind) (by grind)
  rw [← ratio_id] at s
  exact series_sound pos n1 s.1 s.2 r

theorem pieces_sound {e : K → K} (he : IsExp e) {g : Int} (hg : g = 1 ∨ g = -1) {w : Nat} (y a : Nat) (ha : 1 ≤ a)
    (hy : y * 2 ^ a < 2 ^ w) {x : K} {z : Ball} (hz : Holds (e x) z) {c : Ball} (r : expPieces y g a w z = .ok c) :
    Holds (e (x + ((g * y : Int) : K) * 2 ^ (-(w : Int)))) c := by
  unfold expPieces at r
  by_cases y0 : y = 0
  · rw [ite_eq_left y0] at r
    cases r
    subst y0
    have : ((g * ((0 : Nat) : Int) : Int) : K) = 0 := by simp [Ring.intCast_zero]
    rw [this]
    rwa [show x + 0 * 2 ^ (-(w : Int)) = x by grind]
  rw [ite_eq_right y0] at r
  dsimp only at r
  have aw : a < w := by
    have : 1 * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  have hab : a < Min.min w (Max.max (a + 8) (3 * a)) := by omega
  have hbw : Min.min w (Max.max (a + 8) (3 * a)) ≤ w := by omega
  generalize Min.min w (Max.max (a + 8) (3 * a)) = b at *
  obtain ⟨z1, hz1, r⟩ := bind_ok r
  have dm := Nat.div_add_mod y (2 ^ (w - b))
  have ml := Nat.mod_lt y (Nat.two_pow_pos (w - b))
  rw [Nat.mul_comm] at dm
  generalize y / 2 ^ (w - b) = h at *
  have pw : 2 ^ w = 2 ^ (w - b) * 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  have hy' : (y - h * 2 ^ (w - b)) * 2 ^ b < 2 ^ w := by
    rw [pw]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)
  have hx : Holds (e (x + ((g * h : Int) : K) * 2 ^ (-(b : Int)))) z1 := by
    unfold piece at hz1
    split at hz1
    · next h0 =>
      cases hz1
      subst h0
      have : ((g * ((0 : Nat) : Int) : Int) : K) = 0 := by simp [Ring.intCast_zero]
      rw [this]
      rwa [show x + 0 * 2 ^ (-(b : Int)) = x by grind]
    · next h0 =>
      obtain ⟨s, hs, hz1⟩ := bind_ok hz1
      have q : 1 ≤ (b : Int) - len h := by
        have l := len_le (show 0 < h by omega)
        have : h * 2 ^ a < 2 ^ b := by
          have : h * 2 ^ (w - b) * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
          refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (w - b)) ?_
          rw [← pw, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (w - b)) h]
          omega
        have : 2 ^ ((len h - 1).toNat + a) < 2 ^ b := by
          rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l.1) this
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp this
        omega
      rw [he.add]
      exact mul_sound hz (piece_sound he hg q hs) hz1
  have ih := pieces_sound he hg (y - h * 2 ^ (w - b)) b (by omega) hy' hx r
  have e1 : (y : Int) = h * 2 ^ (w - b) + ((y - h * 2 ^ (w - b) : Nat) : Int) := by
    have : y = h * 2 ^ (w - b) + (y - h * 2 ^ (w - b)) := by omega
    exact_mod_cast this
  have e2 : (2 : K) ^ (-(b : Int)) = 2 ^ (w - b) * 2 ^ (-(w : Int)) := by
    rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
  rw [e1]
  generalize ((y - h * 2 ^ (w - b) : Nat) : Int) = y' at *
  rw [Int.mul_add, Ring.intCast_add, ← Int.mul_assoc, Ring.intCast_mul, cast_pow]
  rw [e2] at ih
  rwa [show x + (((g * h : Int) : K) * 2 ^ (w - b) + ((g * y' : Int) : K)) * 2 ^ (-(w : Int)) =
    x + ((g * h : Int) : K) * (2 ^ (w - b) * 2 ^ (-(w : Int))) + ((g * y' : Int) : K) * 2 ^ (-(w : Int)) by grind]
termination_by if y = 0 then 0 else w - a + 1
decreasing_by
  rw [ite_eq_right y0]
  split <;> omega

theorem squared_sound {e : K → K} (he : IsExp e) {w : Int} (s : Nat) {x : K} {z c : Ball} (h : Holds (e x) z)
    (r : squared s z w = .ok c) : Holds (e (x * 2 ^ s)) c := by
  induction s generalizing x z with
  | zero => cases r; rwa [Semiring.pow_zero, show x * 1 = x by grind]
  | succ s ih =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    have := ih (x := x + x) (by rw [he.add]; exact mul_sound h h hy) r
    rwa [show x * 2 ^ (s + 1) = (x + x) * 2 ^ s by rw [Semiring.pow_succ]; grind]

/-- m 2^k, rounded down. -/
theorem shift_near (m : Nat) (k : Int) :
    (((shift m k : Nat) : Int) : K) ≤ ((m : Int) : K) * 2 ^ k ∧ ((m : Int) : K) * 2 ^ k ≤ (((shift m k : Nat) : Int) : K) + 1 := by
  unfold shift
  split
  · next h =>
    obtain ⟨n, rfl⟩ : ∃ n : Nat, k = n := ⟨k.toNat, by omega⟩
    rw [Field.zpow_natCast, Int.toNat_natCast, Int.natCast_mul, Int.natCast_pow, Ring.intCast_mul]
    rw [show (((2 : Nat) : Int)) = 2 by rfl, cast_pow]
    constructor <;> grind
  · next h =>
    obtain ⟨n, rfl⟩ : ∃ n : Nat, k = -(n : Int) := ⟨(-k).toNat, by omega⟩
    rw [Int.neg_neg, Int.toNat_natCast, Field.zpow_neg_natCast]
    have dm := Nat.div_add_mod m (2 ^ n)
    have ml := Nat.mod_lt m (Nat.two_pow_pos n)
    rw [Nat.mul_comm] at dm
    generalize m / 2 ^ n = d at *
    have a := le_cast (K := K) (show (d : Int) * 2 ^ n ≤ m by have : d * 2 ^ n ≤ m := (by omega); exact_mod_cast this)
    have b := le_cast (K := K) (show (m : Int) ≤ (d + 1) * 2 ^ n by
      have : m ≤ (d + 1) * 2 ^ n := by rw [Nat.add_mul]; omega
      exact_mod_cast this)
    rw [Ring.intCast_mul, cast_pow] at a b
    rw [Ring.intCast_add, Ring.intCast_one] at b
    have p := pow_pos (K := K) n
    have e : ((m : Int) : K) = ((m : Int) : K) * ((2 : K) ^ n)⁻¹ * (2 : K) ^ n := by grind
    constructor <;> apply le_of_mul p <;> rw [← e] <;> assumption

theorem middle_sound {e : K → K} (he : IsExp e) {x : Ball} {p : Int} (hp : 0 < p) {c : Ball} (r : expMiddle x p = .ok c) :
    Holds (e ((x.m : K) * 2 ^ x.e)) c := by
  unfold expMiddle at r
  split at r
  · next m0 =>
    cases r
    rw [m0, Ring.intCast_zero, show (0 : K) * 2 ^ x.e = 0 by grind, exp_zero he, ← intCast_one]
    exact lit_sound 1
  next m0 =>
  dsimp only at r
  have mp : 0 < x.m.natAbs := by omega
  have l1 := lt_len x.m.natAbs
  have l2 := len_le mp
  have l3 := len_nonneg p.toNat
  generalize hs : Max.max 0 (len x.m.natAbs + x.e + 16) = s at *
  generalize hw : (p + s + 2 * len p.toNat + 8).toNat = w at *
  have s0 : 0 ≤ s := by omega
  have w0 : 0 < w := by omega
  replace ⟨y, hy, r⟩ := bind_ok r
  replace ⟨u, hu, r⟩ := bind_ok r
  replace ⟨v, hv, r⟩ := bind_ok r
  have sn := shift_near (K := K) x.m.natAbs (x.e - s + w)
  -- the pieces begin with a small enough number
  have start : shift x.m.natAbs (x.e - s + w) * 2 ^ (s - (len x.m.natAbs + x.e)).toNat < 2 ^ w := by
    unfold shift
    split
    · next k0 =>
      refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right l1 (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) ?_
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · next k0 =>
      have : x.m.natAbs / 2 ^ (-(x.e - s + w)).toNat * 2 ^ (-(x.e - s + w)).toNat ≤ x.m.natAbs := Nat.div_mul_le_self _ _
      generalize x.m.natAbs / 2 ^ (-(x.e - s + w)).toNat = d at *
      refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (-(x.e - s + w)).toNat) ?_
      have h1 : d * 2 ^ (-(x.e - s + w)).toNat * 2 ^ (s - (len x.m.natAbs + x.e)).toNat < 2 ^ (len x.m.natAbs).toNat * 2 ^ (s - (len x.m.natAbs + x.e)).toNat :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at h1 ⊢
      rw [show w + (-(x.e - s + w)).toNat = (len x.m.natAbs).toNat + (s - (len x.m.natAbs + x.e)).toNat by omega]
      rwa [Nat.mul_right_comm]
  have hg : (if x.m < 0 then (-1 : Int) else 1) = 1 ∨ (if x.m < 0 then (-1 : Int) else 1) = -1 := by split <;> simp
  have hm : x.m = (if x.m < 0 then (-1 : Int) else 1) * x.m.natAbs := by split <;> omega
  generalize (if x.m < 0 then (-1 : Int) else 1) = g at *
  have one : Holds (e 0) (lit 1) := by rw [exp_zero he, ← intCast_one]; exact lit_sound 1
  have a := pieces_sound he hg _ _ (by omega) start one hy
  generalize shift x.m.natAbs (x.e - s + w) = t at *
  -- what was cut off
  have z : ∃ d : K, -(2 ^ (-(w : Int))) ≤ d ∧ d ≤ 2 ^ (-(w : Int)) ∧
      (x.m : K) * 2 ^ x.e = (0 + ((g * t : Int) : K) * 2 ^ (-(w : Int)) + d) * 2 ^ s.toNat := by
    have ps := zpow_pos (K := K) (-(w : Int))
    have e1 : (2 : K) ^ x.e = 2 ^ (x.e - s + w) * 2 ^ (-(w : Int)) * 2 ^ s.toNat := by
      rw [← Field.zpow_natCast 2 s.toNat, ← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    refine ⟨(g : K) * (((x.m.natAbs : Int) : K) * 2 ^ (x.e - s + w) - ((t : Int) : K)) * 2 ^ (-(w : Int)), ?_, ?_, ?_⟩
    · have := OrderedRing.mul_le_mul_of_nonneg_right (show -1 ≤ (g : K) * (((x.m.natAbs : Int) : K) * 2 ^ (x.e - s + w) - ((t : Int) : K)) by
        rcases hg with rfl | rfl
        · rw [Ring.intCast_one]; grind
        · rw [Ring.intCast_neg, Ring.intCast_one]; grind) (Std.le_of_lt ps)
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_right (show (g : K) * (((x.m.natAbs : Int) : K) * 2 ^ (x.e - s + w) - ((t : Int) : K)) ≤ 1 by
        rcases hg with rfl | rfl
        · rw [Ring.intCast_one]; grind
        · rw [Ring.intCast_neg, Ring.intCast_one]; grind) (Std.le_of_lt ps)
      grind
    · have hm : (x.m : K) = ((g * x.m.natAbs : Int) : K) := congrArg (fun i : Int => (i : K)) hm
      rw [Ring.intCast_mul] at hm
      rw [hm, e1, Ring.intCast_mul]
      grind
  obtain ⟨d, d1, d2, z⟩ := z
  have small := exp_small he d1 d2 (by
    have := zpow_mono (K := K) (show -(w : Int) ≤ 0 by omega)
    rwa [Field.zpow_zero] at this)
  have dbl : (2 : K) * 2 ^ (-(w : Int)) = 2 ^ (1 - (w : Int)) := by
    rw [show 1 - (w : Int) = -(w : Int) + 1 by omega, Field.zpow_add two_ne, Field.zpow_one]; grind
  rw [dbl] at small
  have b := add_sound a (mul_sound a (unit_ball small.1 small.2) hu) hv
  generalize 0 + ((g * t : Int) : K) * 2 ^ (-(w : Int)) = q at *
  rw [show e q + e q * (e d - 1) = e (q + d) by rw [he.add]; grind] at b
  rw [z]
  exact squared_sound he s.toNat b r

/-- From the middle of the ball to all of it. -/
theorem rest_sound {e : K → K} (he : IsExp e) {x : K} {a z d c : Ball} {p : Int} (r1 : ¬ 0 < len a.r + a.e) (hx : Holds x a)
    (m : Holds (e ((a.m : K) * 2 ^ a.e)) z) (hd : expRest a p = .ok d) (r : mul z d p = .ok c) : Holds (e x) c := by
  have t1 : ((a.r : Int) : K) * 2 ^ a.e ≤ 1 := by
    have l := lt_len a.r
    have l0 := len_nonneg a.r
    have l := le_cast (K := K) (show (a.r : Int) ≤ 2 ^ (len a.r).toNat by exact_mod_cast Nat.le_of_lt l)
    rw [cast_pow, ← Field.zpow_natCast] at l
    have := OrderedRing.mul_le_mul_of_nonneg_right l (Std.le_of_lt (zpow_pos (K := K) a.e))
    rw [← Field.zpow_add two_ne] at this
    have := zpow_mono (K := K) (show ((len a.r).toNat : Int) + a.e ≤ 0 by omega)
    rw [Field.zpow_zero] at this
    grind
  unfold Holds at hx
  rw [Ring.intCast_sub, Ring.intCast_add] at hx
  have s := exp_small he (d := x - (a.m : K) * 2 ^ a.e) (t := ((a.r : Int) : K) * 2 ^ a.e) (by grind) (by grind) t1
  have hd : Holds (e (x - (a.m : K) * 2 ^ a.e)) d := by
    unfold expRest at hd
    split at hd
    · next r0 =>
      cases hd
      rw [r0, show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero] at s
      rw [show e (x - (a.m : K) * 2 ^ a.e) = 1 by grind, ← intCast_one]
      exact lit_sound 1
    · have dbl : (2 : K) * (((a.r : Int) : K) * 2 ^ a.e) = ((a.r : Int) : K) * 2 ^ (a.e + 1) := by
        rw [Field.zpow_add two_ne, Field.zpow_one]; grind
      rw [dbl] at s
      have := add_sound (lit_sound 1) (holds_zero s.1 s.2) hd
      rw [Ring.intCast_one] at this
      rwa [show 1 + (e (x - (a.m : K) * 2 ^ a.e) - 1) = e (x - (a.m : K) * 2 ^ a.e) by grind] at this
  have := mul_sound m hd r
  rwa [← he.add, show (a.m : K) * 2 ^ a.e + (x - (a.m : K) * 2 ^ a.e) = x by grind] at this

/-- **The ball of `exp` holds e^x**, for each x in the ball it was given. -/
theorem expLong_sound {e : K → K} (he : IsExp e) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : expLong a p = .ok c) :
    Holds (e x) c := by
  unfold expLong at r
  split at r
  · cases r
  next r1 =>
  split at r
  · cases r
  obtain ⟨z, hz, r⟩ := bind_ok r
  obtain ⟨d, hd, r⟩ := bind_ok r
  have m := middle_sound he hp hz
  exact rest_sound he r1 hx m hd r

end
end Edoxa.Ball
