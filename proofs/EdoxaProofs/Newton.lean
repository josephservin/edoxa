/-
Division of long integers by Newton's method (edoxac/runtime/mag.h: inverseNewton, divNewton).

A number of n limbs is an integer below B^n; the program has B = 2^64, and here any even B from 26 on will do. The model follows the
program step by step, with the lengths that it uses, so also with what it leaves out: digits that are cut off, and products of which only
the rest modulo B^L - 1 is computed. It says nothing of the transforms and of the arithmetic on limbs, which are tested against GMP.

* `seen_eq`          from its rest modulo B^L - 1 a small number is known, with its sign
* `step_near`        Newton's step, with all that is cut off, gives an inverse of twice the length
* `inverse_near`     **the inverse x of d, of k limbs, is right: |d x - B^2k| <= 2 B^k**
* `error_seen`, `product_whole`, `quotient_whole`   L is large enough where the program relies on it
* `block_near`       a block of the quotient is nearly right: the rest is between -5 B^n and 4 B^n, so n + 1 limbs tell it
* `block_right`      after the correction it is right
* `division_right`   **quotient and rest are those of the division**
-/
namespace Edoxa.Newton

/-! ### One step of the inverse, without the powers -/

/-- `x` is nearly k^2 / d, where k = B^(length of d). -/
def Near (k d x : Int) : Prop := -(2 * k) ≤ d * x - k * k ∧ d * x - k * k ≤ 2 * k

theorem near_pos {k d x : Int} (hk : 4 ≤ k) (hd : k ≤ 2 * d) (h : Near k d x) : 0 ≤ x ∧ x ≤ 2 * k + 4 := by
  obtain ⟨h1, h2⟩ := h
  have kk : 4 * k ≤ k * k := Int.mul_le_mul_of_nonneg_right hk (by omega)
  constructor
  · apply Classical.byContradiction; intro hx
    have : d * x ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · apply Classical.byContradiction; intro hx
    have a : d * (2 * k + 5) ≤ d * x := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have b : k * (2 * k + 5) ≤ (2 * d) * (2 * k + 5) := Int.mul_le_mul_of_nonneg_right hd (by omega)
    grind

/-- The error e = d x1 - k h is small: d = d1 p + d0, k = p h. -/
theorem error_small {p h d1 d0 x1 : Int} (hp : 1 ≤ p) (hh : 4 ≤ h) (h0 : 0 ≤ d0) (h0' : d0 < p) (hd : h ≤ 2 * d1)
    (n : Near h d1 x1) :
    -(2 * (p * h)) ≤ (d1 * p + d0) * x1 - p * h * h ∧ (d1 * p + d0) * x1 - p * h * h ≤ 5 * (p * h) := by
  obtain ⟨x0, x2⟩ := near_pos hh hd n
  obtain ⟨n1, n2⟩ := n
  have a : p * (-(2 * h)) ≤ p * (d1 * x1 - h * h) := Int.mul_le_mul_of_nonneg_left n1 (by omega)
  have b : p * (d1 * x1 - h * h) ≤ p * (2 * h) := Int.mul_le_mul_of_nonneg_left n2 (by omega)
  have c : 0 ≤ d0 * x1 := Int.mul_nonneg h0 x0
  have d : d0 * x1 ≤ p * (2 * h + 4) := Int.mul_le_mul (by omega) x2 x0 (by omega)
  have e : p * 4 ≤ p * h := Int.mul_le_mul_of_nonneg_left hh (by omega)
  constructor <;> grind

theorem square_ring (p h : Int) : 25 * (p * (h * h)) * p = 5 * (p * h) * (5 * (p * h)) := by grind

theorem step_ring (h p e1 e0 r : Int) {s : Int} (hs : s = 1 ∨ s = -1) :
    h * h * (p * h * h + s * (e1 * p + e0)) - s * ((p * h * h + s * (e1 * p + e0)) * e1 - r) - h * h * (p * h * h) =
      s * (e0 * (h * h) + r) - e1 * (e1 * p + e0) := by
  rcases hs with h | h <;> subst h <;> grind

/-- Newton's step. e = s |e|, |e| = e1 p + e0, x1 e1 = t q + r, and x = x1 p - s t. -/
theorem step_near {p h q d x1 e s e1 e0 t r : Int} (hp : 1 ≤ p) (hq : 1 ≤ q) (hh : 26 * p ≤ h) (hpq : p * q = h * h)
    (hd0 : 0 ≤ d) (hd : d ≤ p * h) (he : d * x1 - p * h * h = e) (hs : s = 1 ∨ s = -1)
    (e_eq : e = s * (e1 * p + e0)) (h1 : 0 ≤ e1) (h0 : 0 ≤ e0) (h0' : e0 < p) (hE : e1 * p + e0 ≤ 5 * (p * h))
    (t_eq : x1 * e1 = t * q + r) (r0 : 0 ≤ r) (r1 : r < q) :
    Near (p * h) d (x1 * p - s * t) := by
  have hqp : 0 < q * p := Int.mul_pos (by omega) (by omega)
  -- q (d x - k^2) = s (e0 h^2 - e e1 + d r)
  have key : q * (d * (x1 * p - s * t) - p * h * (p * h)) = s * (e0 * (h * h) + d * r) - e1 * (e1 * p + e0) := by
    have k1 : q * (d * (x1 * p - s * t) - p * h * (p * h)) = p * q * (d * x1) - s * (d * (t * q)) - p * q * (p * h * h) := by grind
    have k2 : t * q = x1 * e1 - r := by omega
    have k3 : d * x1 = p * h * h + e := by omega
    have k4 : d * (x1 * e1 - r) = (p * h * h + e) * e1 - d * r := by rw [← k3]; grind
    rw [k1, k2, k4, k3, hpq, e_eq]
    exact step_ring _ _ _ _ _ hs
  have a1 : 0 ≤ e0 * (h * h) := Int.mul_nonneg h0 (by rw [← hpq]; exact Int.mul_nonneg (by omega) (by omega))
  have a2 : e0 * (h * h) ≤ p * (p * q) := by
    rw [← hpq]; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) (by omega))
  have b1 : 0 ≤ d * r := Int.mul_nonneg hd0 r0
  have b2 : d * r ≤ p * h * q := Int.mul_le_mul hd (by omega) r0 (Int.le_trans hd0 hd)
  -- |e| e1 p <= |e|^2 <= 25 p^2 h^2
  have hm : 0 ≤ e1 * p := Int.mul_nonneg h1 (by omega)
  have ph : 0 ≤ p * h := Int.le_trans hd0 hd
  have c0 : 0 ≤ e1 * (e1 * p + e0) := Int.mul_nonneg h1 (by omega)
  have c1 : e1 * p * (e1 * p + e0) ≤ 5 * (p * h) * (5 * (p * h)) := Int.mul_le_mul (by omega) hE (by omega) (by omega)
  have c2 : e1 * (e1 * p + e0) ≤ 25 * (p * (p * q)) := by
    apply Int.le_of_mul_le_mul_right (a := p) _ (by omega)
    have l : e1 * (e1 * p + e0) * p = e1 * p * (e1 * p + e0) := by rw [Int.mul_right_comm]
    have r : 25 * (p * (p * q)) * p = 5 * (p * h) * (5 * (p * h)) := by rw [hpq, square_ring]
    rw [l, r]; exact c1
  have w : p * (26 * p) * q ≤ p * h * q :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hh (by omega)) (by omega)
  constructor
  · apply Int.le_of_mul_le_mul_left (a := q) _ (by omega)
    rw [key]
    rcases hs with h | h <;> subst h <;> grind
  · apply Int.le_of_mul_le_mul_left (a := q) _ (by omega)
    rw [key]
    rcases hs with h | h <;> subst h <;> grind

/-! ### One block of the quotient -/

/-- u = u1 n + u0 with n = k s, v = d s + v0, u < v w, w <= k; g = u1 x / k, rounded down: the rest is small. -/
theorem block_near {k s d v0 u1 u0 x w g r : Int} (hk : 4 ≤ k) (hs : 1 ≤ s) (hd : k ≤ 2 * d) (hd' : d < k) (n : Near k d x)
    (v1 : 0 ≤ v0) (v2 : v0 < s) (u2 : 0 ≤ u0) (u3 : u0 < k * s) (u4 : 0 ≤ u1) (u5 : u1 ≤ w) (hw : w ≤ k)
    (g_eq : u1 * x = g * k + r) (r0 : 0 ≤ r) (r1 : r < k) :
    -(5 * (k * s)) ≤ u1 * (k * s) + u0 - g * (d * s + v0) ∧ u1 * (k * s) + u0 - g * (d * s + v0) ≤ 4 * (k * s) := by
  obtain ⟨x0, x1⟩ := near_pos hk hd n
  obtain ⟨n1, n2⟩ := n
  have key : k * (u1 * (k * s) + u0 - g * (d * s + v0)) = k * u0 + r * (d * s + v0) - u1 * ((d * x - k * k) * s) - u1 * (x * v0) := by
    grind
  have ks : 0 ≤ k * s := Int.mul_nonneg (by omega) (by omega)
  have vlt : d * s + v0 ≤ k * s := by
    have : (d + 1) * s ≤ k * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  have v3 : 0 ≤ d * s + v0 := Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) v1
  have a1 : 0 ≤ k * u0 := Int.mul_nonneg (by omega) u2
  have a2 : k * u0 ≤ k * (k * s) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have b1 : 0 ≤ r * (d * s + v0) := Int.mul_nonneg r0 v3
  have b2 : r * (d * s + v0) ≤ k * (k * s) := Int.mul_le_mul (by omega) vlt v3 (by omega)
  have e1 : -(2 * k) * s ≤ (d * x - k * k) * s := Int.mul_le_mul_of_nonneg_right n1 (by omega)
  have e2 : (d * x - k * k) * s ≤ 2 * k * s := Int.mul_le_mul_of_nonneg_right n2 (by omega)
  have c1 : u1 * (-(2 * k) * s) ≤ u1 * ((d * x - k * k) * s) := Int.mul_le_mul_of_nonneg_left e1 u4
  have c2 : u1 * ((d * x - k * k) * s) ≤ u1 * (2 * k * s) := Int.mul_le_mul_of_nonneg_left e2 u4
  have c3 : u1 * (k * s) ≤ k * (k * s) := Int.mul_le_mul_of_nonneg_right (by omega) ks
  have d1 : 0 ≤ u1 * (x * v0) := Int.mul_nonneg u4 (Int.mul_nonneg x0 v1)
  have d2 : x * v0 ≤ (2 * k + 4) * s := Int.mul_le_mul x1 (by omega) v1 (by omega)
  have d3 : u1 * (x * v0) ≤ k * ((2 * k + 4) * s) := Int.mul_le_mul (by omega) d2 (Int.mul_nonneg x0 v1) (by omega)
  have f : 4 * (k * s) ≤ k * (k * s) := Int.mul_le_mul_of_nonneg_right hk ks
  constructor
  · apply Int.le_of_mul_le_mul_left (a := k) _ (by omega)
    rw [key]; grind
  · apply Int.le_of_mul_le_mul_left (a := k) _ (by omega)
    rw [key]; grind

/-! ### Numbers modulo m - 1, where m = B^L -/

/-- What the program takes the L limbs r for: if the highest bit is set, for a negative number. -/
def signed (m r : Int) : Int := if m ≤ 2 * r then r - (m - 1) else r

theorem signed_eq {m r e j : Int} (hm : 4 ≤ m) (r0 : 0 ≤ r) (r1 : r < m) (h : r = e + j * (m - 1)) (e0 : -m + 2 ≤ 2 * e) (e1 : 2 * e < m) :
    signed m r = e := by
  have j0 : 0 ≤ j := by
    apply Classical.byContradiction; intro c
    have : j * (m - 1) ≤ (-1) * (m - 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have j1 : j ≤ 1 := by
    apply Classical.byContradiction; intro c
    have : 2 * (m - 1) ≤ j * (m - 1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  unfold signed
  rcases (by omega : j = 0 ∨ j = 1) with c | c <;> subst c <;> split <;> omega

/-- e, computed modulo m - 1. -/
def seen (m e : Int) : Int := signed m (e % (m - 1))

theorem seen_eq {m e : Int} (hm : 4 ≤ m) (e0 : -m + 2 ≤ 2 * e) (e1 : 2 * e < m) : seen m e = e := by
  have a := Int.emod_nonneg e (show m - 1 ≠ 0 by omega)
  have b := Int.emod_lt_of_pos e (show 0 < m - 1 by omega)
  have c := Int.mul_ediv_add_emod e (m - 1)
  exact signed_eq (j := -(e / (m - 1))) hm a (by omega) (by rw [Int.neg_mul, Int.mul_comm (e / (m - 1))]; omega) e0 e1

/-! ### Powers -/

section
variable {B : Int}

theorem pow_pos (hB : 26 ≤ B) (n : Nat) : 1 ≤ B ^ n := Int.pow_pos (by omega)

theorem pow_step (hB : 26 ≤ B) {i j : Nat} (h : i < j) : 26 * B ^ i ≤ B ^ j := by
  obtain ⟨c, rfl⟩ : ∃ c, j = i + 1 + c := ⟨j - i - 1, by omega⟩
  rw [Int.pow_add, Int.pow_succ]
  have a := pow_pos hB i
  have b : B ^ i * 26 ≤ B ^ i * B := Int.mul_le_mul_of_nonneg_left hB (by omega)
  have c' : B ^ i * B * 1 ≤ B ^ i * B * B ^ c := Int.mul_le_mul_of_nonneg_left (pow_pos hB c) (by omega)
  omega

theorem pow_le (hB : 26 ≤ B) {i j : Nat} (h : i ≤ j) : B ^ i ≤ B ^ j := by
  rcases (by omega : i = j ∨ i < j) with e | e
  · rw [e]; exact Int.le_refl _
  · have := pow_step hB e; have := pow_pos hB i; omega

theorem pow_even (h2 : B % 2 = 0) {n : Nat} (h : 1 ≤ n) : B ^ n % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Int.pow_succ, Int.mul_emod, h2]; simp

/-! ### The inverse -/

/-- `inverseNewton`. `len k`: how many limbs the transform for k limbs has. -/
def inverse (B : Int) (len : Nat → Nat) (d : Int) (k : Nat) : Int :=
  if k < 400 then B ^ (2 * k) / d
  else
    let h := k / 2 + 1
    let l := k - h
    let x1 := inverse B len (d / B ^ l) h
    let e := seen (B ^ len k) (d * x1 - B ^ (k + h))
    let t := x1 * (e.natAbs / B ^ l) / B ^ (2 * h - l)
    if e < 0 then x1 * B ^ l + t else x1 * B ^ l - t
termination_by k

/-- The upper limbs of d. -/
theorem upper {d : Int} {l h : Nat} (hB : 26 ≤ B) (h2 : B % 2 = 0) (hh : 1 ≤ h) (hd : B ^ (l + h) ≤ 2 * d) (hd' : d < B ^ (l + h)) :
    B ^ h ≤ 2 * (d / B ^ l) ∧ d / B ^ l < B ^ h ∧ d = d / B ^ l * B ^ l + d % B ^ l ∧ 0 ≤ d % B ^ l ∧ d % B ^ l < B ^ l := by
  have p := pow_pos hB l
  have a := Int.emod_nonneg d (show B ^ l ≠ 0 by omega)
  have b := Int.emod_lt_of_pos d (show 0 < B ^ l by omega)
  have c := Int.mul_ediv_add_emod d (B ^ l)
  rw [Int.mul_comm] at c
  rw [Int.pow_add] at hd hd'
  have ev := pow_even h2 hh
  refine ⟨?_, ?_, by omega, a, b⟩
  · apply Classical.byContradiction; intro n
    have : (2 * (d / B ^ l) + 2) * B ^ l ≤ B ^ h * B ^ l := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (B ^ h)] at this
    omega
  · apply Int.ediv_lt_of_lt_mul (by omega); rw [Int.mul_comm]; exact hd'

/-- The error of the shorter inverse is seen. -/
theorem error_seen (hB : 26 ≤ B) {k L : Nat} (hL : k + 3 ≤ L) {e : Int} (h : -(2 * B ^ k) ≤ e ∧ e ≤ 5 * B ^ k) : seen (B ^ L) e = e := by
  have := pow_step hB (show k < L by omega)
  have := pow_pos hB k
  exact seen_eq (by omega) (by omega) (by omega)

theorem inverse_near (hB : 26 ≤ B) (h2 : B % 2 = 0) {len : Nat → Nat} (hl : ∀ k, k + 3 ≤ len k) (k : Nat) :
    ∀ d : Int, 1 ≤ k → B ^ k ≤ 2 * d → d < B ^ k → Near (B ^ k) d (inverse B len d k) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro d k1 hd hd'
  have bk := pow_pos hB k
  unfold inverse
  split
  · have a := Int.mul_ediv_add_emod (B ^ (2 * k)) d
    have b := Int.emod_nonneg (B ^ (2 * k)) (show d ≠ 0 by omega)
    have c := Int.emod_lt_of_pos (B ^ (2 * k)) (show 0 < d by omega)
    have e : B ^ (2 * k) = B ^ k * B ^ k := by rw [← Int.pow_add]; congr 1; omega
    unfold Near
    rw [e] at a b c ⊢
    omega
  · rename_i big
    dsimp only
    generalize hh : k / 2 + 1 = h
    generalize hl' : k - h = l
    have kk : k = l + h := by omega
    have hd1 := hd; have hd1' := hd'
    rw [kk] at hd1 hd1'
    obtain ⟨u1, u2, u3, u4, u5⟩ := upper hB h2 (by omega) hd1 hd1'
    have n := ih h (by omega) (d / B ^ l) (by omega) u1 u2
    have pl := pow_pos hB l
    have h4 : 4 ≤ B ^ h := by have := pow_step hB (show 0 < h by omega); simp at this; omega
    generalize inverse B len (d / B ^ l) h = x1 at n ⊢
    have bkk : B ^ k = B ^ l * B ^ h := by rw [kk, Int.pow_add]
    have bkh : B ^ (k + h) = B ^ l * B ^ h * B ^ h := by rw [Int.pow_add, bkk]
    have err := error_small pl h4 u4 u5 u1 n
    rw [← u3] at err
    rw [error_seen hB (hl k) (by rw [bkh, bkk]; exact err), bkh]
    generalize he : d * x1 - B ^ l * B ^ h * B ^ h = e at err ⊢
    have q1 := pow_pos hB (2 * h - l)
    have pq : B ^ l * B ^ (2 * h - l) = B ^ h * B ^ h := by rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    have w := pow_step hB (show l < h by omega)
    have a := Int.mul_ediv_add_emod (e.natAbs : Int) (B ^ l)
    have b := Int.emod_nonneg (e.natAbs : Int) (show B ^ l ≠ 0 by omega)
    have c := Int.emod_lt_of_pos (e.natAbs : Int) (show 0 < B ^ l by omega)
    have f : 0 ≤ (e.natAbs : Int) / B ^ l := Int.ediv_nonneg (by omega) (by omega)
    rw [Int.mul_comm] at a
    generalize (e.natAbs : Int) / B ^ l = e1 at a f ⊢
    have a' := Int.mul_ediv_add_emod (x1 * e1) (B ^ (2 * h - l))
    have b' := Int.emod_nonneg (x1 * e1) (show B ^ (2 * h - l) ≠ 0 by omega)
    have c' := Int.emod_lt_of_pos (x1 * e1) (show 0 < B ^ (2 * h - l) by omega)
    rw [Int.mul_comm] at a'
    rw [bkk] at hd hd' ⊢
    have small : e1 * B ^ l + (e.natAbs : Int) % B ^ l ≤ 5 * (B ^ l * B ^ h) := by omega
    split
    · have := step_near (s := -1) pl q1 w pq (by omega) (by omega) he (Or.inr rfl) (by omega) f b c small a'.symm b' c'
      rw [show ∀ t : Int, x1 * B ^ l + t = x1 * B ^ l - -1 * t by intro t; omega]
      exact this
    · have := step_near (s := 1) pl q1 w pq (by omega) (by omega) he (Or.inl rfl) (by omega) f b c small a'.symm b' c'
      rw [show ∀ t : Int, x1 * B ^ l - t = x1 * B ^ l - 1 * t by intro t; omega]
      exact this

/-- The product x1 e1 in the step is less than B^L - 1: all of it is computed. -/
theorem product_whole (hB : 26 ≤ B) {k h L : Nat} (hh : h = k / 2 + 1) (hL : k + 3 ≤ L) {x1 e1 : Int} (hx : x1 ≤ 2 * B ^ h + 4)
    (he : e1 ≤ 5 * B ^ h) (e0 : 0 ≤ e1) : x1 * e1 < B ^ L - 1 := by
  have a : x1 * e1 ≤ (2 * B ^ h + 4) * (5 * B ^ h) := Int.mul_le_mul hx he e0 (by have := pow_pos hB h; omega)
  have b := pow_step hB (show 2 * h < L by omega)
  have c : B ^ (2 * h) = B ^ h * B ^ h := by rw [← Int.pow_add]; congr 1; omega
  have d := pow_step hB (show 0 < h by omega)
  have e : 26 * B ^ h ≤ B ^ h * B ^ h := Int.mul_le_mul_of_nonneg_right (by simpa using d) (by have := pow_pos hB h; omega)
  have f := pow_pos hB h
  rw [c] at b
  grind

/-- And so is the product of the inverse and the upper limbs of u, with 2 k + 1 limbs. -/
theorem quotient_whole (hB : 26 ≤ B) {k L : Nat} (h1 : 1 ≤ k) (hL : 2 * k + 1 ≤ L) {x u1 : Int} (hx : x ≤ 2 * B ^ k + 4)
    (x0 : 0 ≤ x) (hu : u1 < B ^ k) : u1 * x < B ^ L - 1 := by
  have p := pow_pos hB k
  have a : u1 * x ≤ B ^ k * (2 * B ^ k + 4) := Int.mul_le_mul (by omega) hx x0 (by omega)
  have b := pow_step hB (show 2 * k < L by omega)
  have c : B ^ (2 * k) = B ^ k * B ^ k := by rw [← Int.pow_add]; congr 1; omega
  have d := pow_step hB (show 0 < k by omega)
  have e : 26 * B ^ k ≤ B ^ k * B ^ k := Int.mul_le_mul_of_nonneg_right (by simpa using d) (by omega)
  rw [c] at b
  grind

/-! ### The quotient -/

/-- The loop that subtracts v from s as long as it can: how often, and what is left. -/
def often (v s : Nat) : Nat × Nat :=
  if 0 < v ∧ v ≤ s then ((often v (s - v)).1 + 1, (often v (s - v)).2) else (0, s)
termination_by s

theorem often_eq {v : Nat} (hv : 0 < v) (s : Nat) : often v s = (s / v, s % v) := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
  unfold often
  split
  · rename_i h
    rw [ih (s - v) (by omega)]
    rw [Nat.div_eq_sub_div hv h.2, Nat.mod_eq_sub_mod h.2]
  · rename_i h
    have : s < v := by omega
    rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]

/-- The correction of the block g by the rest s. -/
def correct (v : Nat) (g s : Int) : Int × Int :=
  if s < 0 then
    let (j, r) := often v s.natAbs
    if r = 0 then (g - j, 0) else (g - j - 1, (v : Int) - r)
  else
    let (j, r) := often v s.natAbs
    (g + j, r)

theorem correct_right {v : Nat} (hv : 0 < v) {w g s : Int} (h : s = w - g * v) :
    w = (correct v g s).1 * v + (correct v g s).2 ∧ 0 ≤ (correct v g s).2 ∧ (correct v g s).2 < v := by
  unfold correct
  rw [often_eq hv]
  have a : ((s.natAbs / v : Nat) : Int) * v + ((s.natAbs % v : Nat) : Int) = s.natAbs := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
  have b : ((s.natAbs % v : Nat) : Int) < v := by exact_mod_cast Nat.mod_lt _ hv
  generalize s.natAbs / v = j at a ⊢
  generalize s.natAbs % v = r at a b ⊢
  simp only
  split
  · split
    · simp only [Int.sub_mul]; omega
    · simp only [Int.sub_mul, Int.one_mul]; omega
  · simp only [Int.add_mul]; omega

/-- One block, of l limbs: w has n + l limbs, and x is the inverse of the upper k limbs of v. -/
def block (B : Int) (L n k l : Nat) (x : Int) (v : Nat) (w : Int) : Int × Int :=
  let q := w / B ^ n * x / B ^ k
  let g := if B ^ l ≤ q then B ^ l - 1 else q
  correct v g (seen (B ^ L) (w - g * v))

theorem block_right (hB : 26 ≤ B) (h2 : B % 2 = 0) {L n k l : Nat} (hL : n + 1 ≤ L) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : l ≤ k)
    {v : Nat} (hv : B ^ n ≤ 2 * v) (hv' : (v : Int) < B ^ n) {x : Int} (hx : Near (B ^ k) ((v : Int) / B ^ (n - k)) x)
    {w : Int} (w0 : 0 ≤ w) (w1 : w < v * B ^ l) :
    let r := block B L n k l x v w
    w = r.1 * v + r.2 ∧ 0 ≤ r.2 ∧ r.2 < v := by
  have pn := pow_pos hB n
  have pl := pow_pos hB l
  have ps := pow_pos hB (n - k)
  have k4 : 4 ≤ B ^ k := by have := pow_step hB (show 0 < k by omega); simp at this; omega
  have nk : B ^ n = B ^ k * B ^ (n - k) := by rw [← Int.pow_add]; congr 1; omega
  have nk' : n = (n - k) + k := by omega
  have hv1 := hv; have hv1' := hv'
  rw [nk'] at hv1 hv1'
  obtain ⟨a1, a2, a3, a4, a5⟩ := upper hB h2 hk hv1 hv1'
  -- the upper limbs of w
  have b1 := Int.mul_ediv_add_emod w (B ^ n)
  have b2 := Int.emod_nonneg w (show B ^ n ≠ 0 by omega)
  have b3 := Int.emod_lt_of_pos w (show 0 < B ^ n by omega)
  have b4 : 0 ≤ w / B ^ n := Int.ediv_nonneg w0 (by omega)
  have b5 : w / B ^ n < B ^ l := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    have : (v : Int) * B ^ l ≤ B ^ n * B ^ l := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_comm (B ^ l)]; omega
  rw [Int.mul_comm] at b1
  -- the quotient, rounded down
  have c1 := Int.mul_ediv_add_emod (w / B ^ n * x) (B ^ k)
  have c2 := Int.emod_nonneg (w / B ^ n * x) (show B ^ k ≠ 0 by omega)
  have c3 := Int.emod_lt_of_pos (w / B ^ n * x) (show 0 < B ^ k by omega)
  rw [Int.mul_comm] at c1
  have near := block_near k4 ps a1 a2 hx a4 a5 b2 (by rw [← nk]; exact b3) b4 (Int.le_of_lt b5) (pow_le hB hl) c1.symm c2 c3
  rw [← nk, ← a3, b1] at near
  intro r
  simp only [r, block]
  generalize w / B ^ n * x / B ^ k = q at near ⊢
  have bounds : ∀ g : Int, -(5 * B ^ n) ≤ w - g * v → w - g * v ≤ 4 * B ^ n → seen (B ^ L) (w - g * v) = w - g * v := by
    intro g g1 g2
    have := pow_step hB (show n < L by omega)
    exact seen_eq (by omega) (by omega) (by omega)
  have v0 : 0 < v := by omega
  split
  · rename_i big
    -- q was too large, so the rest is larger with B^l - 1, but still less than v
    have d1 : (B ^ l - 1) * v ≤ q * v := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have d2 : (B ^ l - 1) * v = v * B ^ l - v := by rw [Int.sub_mul, Int.one_mul, Int.mul_comm]
    rw [bounds _ (by omega) (by omega)]
    exact correct_right v0 rfl
  · rw [bounds _ (by omega) (by omega)]
    exact correct_right v0 rfl

/-- The blocks of u from the top, each with its length: Q and r are what has been found so far. -/
def divide (B : Int) (L n k : Nat) (x : Int) (v : Nat) : Int → Int → List (Nat × Int) → Int × Int
  | Q, r, [] => (Q, r)
  | Q, r, (l, c) :: us =>
    let b := block B L n k l x v (r * B ^ l + c)
    divide B L n k x v (Q * B ^ l + b.1) b.2 us

/-- The number whose upper part is u, and then come these blocks. -/
def number (B : Int) : Int → List (Nat × Int) → Int
  | u, [] => u
  | u, (l, c) :: us => number B (u * B ^ l + c) us

theorem divide_right (hB : 26 ≤ B) (h2 : B % 2 = 0) {L n k : Nat} (hL : n + 1 ≤ L) (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : Nat} (hv : B ^ n ≤ 2 * v) (hv' : (v : Int) < B ^ n) {x : Int} (hx : Near (B ^ k) ((v : Int) / B ^ (n - k)) x)
    (us : List (Nat × Int)) (ok : ∀ b ∈ us, b.1 ≤ k ∧ 0 ≤ b.2 ∧ b.2 < B ^ b.1) :
    ∀ u Q r : Int, u = Q * v + r → 0 ≤ r → r < v →
      let a := divide B L n k x v Q r us
      number B u us = a.1 * v + a.2 ∧ 0 ≤ a.2 ∧ a.2 < v := by
  induction us with
  | nil => intro u Q r h r0 r1; exact ⟨h, r0, r1⟩
  | cons b us ih =>
    obtain ⟨l, c⟩ := b
    intro u Q r h r0 r1
    obtain ⟨o1, o2, o3⟩ := ok (l, c) (by simp)
    simp only at o1 o2 o3
    have p := pow_pos hB l
    have w0 : 0 ≤ r * B ^ l + c := Int.add_nonneg (Int.mul_nonneg r0 (by omega)) o2
    have w1 : r * B ^ l + c < v * B ^ l := by
      have : (r + 1) * B ^ l ≤ v * B ^ l := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul] at this; omega
    obtain ⟨e1, e2, e3⟩ := block_right hB h2 hL hk hkn o1 hv hv' hx w0 w1
    simp only [divide, number]
    refine ih (fun b hb => ok b (by simp [hb])) _ _ _ ?_ e2 e3
    rw [h]
    generalize (block B L n k l x v (r * B ^ l + c)).1 = q at e1 ⊢
    generalize (block B L n k l x v (r * B ^ l + c)).2 = s at e1 ⊢
    grind

/-- `divNewton`: u is r, which is less than v, and then the blocks `us`; v has n limbs, the highest bit set. -/
theorem division_right (hB : 26 ≤ B) (h2 : B % 2 = 0) {len : Nat → Nat} (hl : ∀ k, k + 3 ≤ len k) {L n k : Nat} (hL : n + 1 ≤ L)
    (hk : 1 ≤ k) (hkn : k ≤ n) {v : Nat} (hv : B ^ n ≤ 2 * v) (hv' : (v : Int) < B ^ n)
    (us : List (Nat × Int)) (ok : ∀ b ∈ us, b.1 ≤ k ∧ 0 ≤ b.2 ∧ b.2 < B ^ b.1) {r : Int} (r0 : 0 ≤ r) (r1 : r < v) :
    divide B L n k (inverse B len ((v : Int) / B ^ (n - k)) k) v 0 r us = (number B r us / v, number B r us % v) := by
  have nk : n = (n - k) + k := by omega
  have hv1 := hv; have hv1' := hv'
  rw [nk] at hv1 hv1'
  obtain ⟨a1, a2, -, -, -⟩ := upper hB h2 hk hv1 hv1'
  have hx := inverse_near hB h2 hl k _ hk a1 a2
  obtain ⟨e1, e2, e3⟩ := divide_right hB h2 hL hk hkn hv hv' hx us ok r 0 r (by omega) r0 r1
  generalize divide B L n k (inverse B len ((v : Int) / B ^ (n - k)) k) v 0 r us = a at e1 e2 e3 ⊢
  have v0 : (v : Int) ≠ 0 := by omega
  have : number B r us / v = a.1 := by
    rw [e1, Int.add_comm, Int.add_mul_ediv_right _ _ v0, Int.ediv_eq_zero_of_lt e2 e3, Int.zero_add]
  have m : number B r us % v = a.2 := by
    rw [e1, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt e2 e3]
  rw [this, m]
end

/-- With the limbs of the program. -/
theorem limbs : (26 : Int) ≤ 2 ^ 64 ∧ (2 : Int) ^ 64 % 2 = 0 := by decide

end Edoxa.Newton
