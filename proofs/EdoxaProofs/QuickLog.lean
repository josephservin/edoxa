/-
`log` of `precise` for up to 112 bits (edoxac/runtime/quick.h), and `log` for all.

For x between 2^(k-1) and 2^k, some t near log (2^k / x) is found with whole numbers of 64 bits, a table and six terms. With x e^t = 2^k (1 + d), log x is
k log 2 - t + log (1 + d), and that is d - d^2/2, wrong by at most |d|^3. Nothing is assumed of t: that d is small is tested.

* `guess_free`     whatever t is, the number computed from it is near log x, if d is below 2^-44
* `log_near_quick` log x for the middle of a ball
* `log_sound`      **if x is in the ball a, and `log` of a gives a ball, then x > 0 and log x is in it**

`check.sh` compares the balls with those of the runtime.
-/
import EdoxaProofs.Log
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- log (2 c) 2^62 for c = (2^23 div (129 + 2i)) / 2^16. -/
def logNear64 : List Int := [
  0x2bdcc6d429adac68, 0x2ae0e8cd76104ca0, 0x29e8a506b29c3220, 0x28f3f1cfb85517e5,
  0x2803074238d31c9d, 0x271593ae208d4547, 0x262b8508566c8d74, 0x2544c65a0f658766,
  0x24613fb174712c8d, 0x2380d61357438cd2, 0x22a36b6dded3a26a, 0x21c8de8c0e1136d2,
  0x20f1578a5bf64b7f, 0x201cb1cb63ef5621, 0x1f4a76edf057234b, 0x1e7b17c3cf3b6cdd,
  0x1dae68c84b5d9594, 0x1ce3e997e08aa7f0, 0x1c1c5c693f839d8e, 0x1b56ea8444488904,
  0x1a93af3c6cd1d009, 0x19d31bea13ed3ab6, 0x1914a2e35bba0991, 0x185806773d09d28e,
  0x179e0ee878aabc81, 0x16e5cd668d94db37, 0x162fb18b06c79d2d, 0x157bd3d3bef9773a,
  0x14c9941de973977f, 0x14196323a2a69be1, 0x136b5776bc111697, 0x12bec8fcd062ce9b,
  0x1214296d0898d275, 0x116b2bcb9a3969c6, 0x10c3e1e734da400b, 0x101e5dd5f425e683,
  0x0f7ab1f263cdeed0, 0x0ed88b58674c1f80, 0x0e37f9e377e7b84c, 0x0d98a62b879f0269,
  0x0cfb0603422af2aa, 0x0c5f29f58bf73e29, 0x0bc4b842a081b95f, 0x0b2b535f0ee96cbc,
  0x0a93df724de245e2, 0x09fd92d2ca94656f, 0x096879062b300f01, 0x08d50d3f116b14e4,
  0x08427d5a9e5adb24, 0x07b1b560bda246ad, 0x0721df8057de3bad, 0x0693789021bd09cb,
  0x0606188ba8d6dee6, 0x057a3e93616471bf, 0x04ef0a698d291d46, 0x046571f40e03183e,
  0x03dd09b7e43e7d70, 0x0355dbda1f559f82, 0x02cf781e551ae984, 0x0249e5e58031f96e,
  0x01c625aebcfa2e0a, 0x0142cc9214788871, 0x00c0dc44f5fcf967, 0x003fe01545621780]

/-- log (2 / x) 2^128 for x = A / 2^127 between 1 and 2, about. -/
def logGuess (A : Nat) : Nat :=
  let a := A / 2 ^ 64
  let i := a / 2 ^ 57 % 64
  let r : Int := ((a * (2 ^ 23 / (129 + 2 * i)) : Nat) - 2 ^ 79 : Int) / 2 ^ 17
  let term := fun (j : Int) (s : Int) => 2 ^ 62 / j - r * s / 2 ^ 62
  let s := term 1 (term 2 (term 3 (term 4 (term 5 (2 ^ 62 / 6)))))
  (logNear64.getD i 0 - r * s / 2 ^ 62).toNat * 2 ^ 66

/-- log x 2^128 for x = 2^k A / 2^128, from T for t. -/
def logPart (A : Nat) (k : Int) (T : Nat) : Option Int :=
  let d : Int := (high A (expPart T) : Nat) - 2 ^ 126
  if T < 23 * 2 ^ 123 ∧ d.natAbs < 2 ^ 82 then
    let H : Int := (k.natAbs * logTwo / 2 ^ 64 : Nat)
    some ((if k < 0 then -H else H) - T + 4 * (d - (d.natAbs / 2 ^ 30 * (d.natAbs / 2 ^ 30) / 2 ^ 67 : Nat)))
  else none

/-- log of m 2^e, m > 0, if it is for this. -/
def quickLog (m : Nat) (e p : Int) : Option Ball :=
  let k := len m + e
  if 4 ≤ p ∧ p ≤ 112 ∧ len m ≤ 120 ∧ -2 ^ 40 ≤ e ∧ e ≤ 2 ^ 40 ∧ k.natAbs ≤ 2 ^ 20 ∧ m ≠ 2 ^ (len m - 1).toNat then
    let A := m * 2 ^ (128 - len m).toNat
    match logPart A k (logGuess A) with
    | some z => some { m := z, r := 80, e := -128 }
    | none => none
  else none

/-- `log`. -/
def log (x : Ball) (p : Int) : Result Ball :=
  if x.m + x.r ≤ 0 then .error .negative
  else if x.m ≤ x.r then .error .tooFew
  else if len x.r ≤ 32 then
    match quickLog x.m.toNat x.e p with
    | some z => do
      let z ← round z (p + 8)
      logRest x z p
    | none => logLong x p
  else logLong x p

/-! ### The number from t -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- log (1 + d) is d - d^2/2, but for twice the cube. -/
theorem log_small {e : K → K} (he : IsExp e) (ar : Archimedean K) {s d c : K} (hd : e s = 1 + d) (l : -c ≤ d) (r : d ≤ c) (c1 : c ≤ 1 / 4) :
    -(2 * (c * c * c)) ≤ s - (d - d * d / 2) ∧ s - (d - d * d / 2) ≤ 2 * (c * c * c) := by
  have n : (2 + d) * (1 / (2 + d)) = 1 := by grind
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (2 + d) := ⟨_, rfl⟩
  rw [← hw] at n
  have w0 : 0 ≤ w := by
    apply Classical.byContradiction
    intro g
    have := OrderedRing.mul_nonneg (show 0 ≤ -w by grind) (show 0 ≤ 2 + d by grind)
    grind
  have w1 : w ≤ 1 := by
    have := OrderedRing.mul_nonneg w0 (show 0 ≤ 1 + d by grind)
    grind
  have c0 : 0 ≤ c := by grind
  have b := mul_bound (a := d) (b := w) (A := c) (B := 1) l r (by grind) w1
  have st := log_step he ar (u := d * w) (v := s) (by grind) (by grind) (by rw [hd]; grind) (t := c) (by grind) (by grind)
  -- 2 u - (d - d^2/2) = d^3 w / 2
  have id : d * w + d * w - (d - d * d / 2) = d * d * d * w / 2 := by grind
  have q := mul_bound (a := d) (b := d) (A := c) (B := c) l r l r
  have q := mul_bound (a := d * d) (b := d) (A := c * c) (B := c) q.1 q.2 l r
  have q := mul_bound (a := d * d * d) (b := w) (A := c * c * c) (B := 1) q.1 q.2 (by grind) w1
  constructor <;> grind

/-- The square of d, cut off. -/
theorem square_cut {n : Nat} (l : n < 2 ^ 82) :
    n / 2 ^ 30 * (n / 2 ^ 30) / 2 ^ 67 * 2 ^ 127 ≤ n * n ∧ n * n ≤ (n / 2 ^ 30 * (n / 2 ^ 30) / 2 ^ 67 + 2) * 2 ^ 127 := by
  have e := Nat.div_add_mod n (2 ^ 30)
  have m := Nat.mod_lt n (Nat.two_pow_pos 30)
  have q0 : n / 2 ^ 30 ≤ 2 ^ 52 := by omega
  generalize n / 2 ^ 30 = q at *
  generalize n % 2 ^ 30 = r at *
  have nn : n * n = q * q * 2 ^ 60 + q * r * 2 ^ 31 + r * r := by rw [← e]; grind
  have a : q * r ≤ 2 ^ 52 * 2 ^ 30 := Nat.mul_le_mul q0 (Nat.le_of_lt m)
  have b : r * r ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul (Nat.le_of_lt m) (Nat.le_of_lt m)
  rw [nn]
  generalize q * q = x at *
  generalize q * r = y at *
  generalize r * r = z at *
  omega

/-- The number Q for the square of D. -/
theorem square_near {h : K} (u : Unit128 h) {D : Int} (l : D.natAbs < 2 ^ 82) :
    val h (D.natAbs / 2 ^ 30 * (D.natAbs / 2 ^ 30) / 2 ^ 67) / 2 ≤ (D : K) * h * ((D : K) * h) ∧
    (D : K) * h * ((D : K) * h) ≤ val h (D.natAbs / 2 ^ 30 * (D.natAbs / 2 ^ 30) / 2 ^ 67) / 2 + h := by
  have o := u.one
  have hp := Std.le_of_lt u.pos
  obtain ⟨a, b⟩ := square_cut l
  have sq : (((D.natAbs * D.natAbs : Nat) : Int) : K) = (D : K) * (D : K) := by
    rw [show ((D.natAbs * D.natAbs : Nat) : Int) = D * D from Int.natAbs_mul_self, Ring.intCast_mul]
  generalize D.natAbs / 2 ^ 30 * (D.natAbs / 2 ^ 30) / 2 ^ 67 = Q at *
  have a := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u a) hp
  have b := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u b) hp
  have sv : val h (D.natAbs * D.natAbs) * h = (D : K) * h * ((D : K) * h) := by
    show (((D.natAbs * D.natAbs : Nat) : Int) : K) * h * h = _
    rw [sq]; grind
  have hh : (2 : K) ^ 127 * h = 1 / 2 := by grind
  rw [sv, val_mul h Q, cast_nat_pow, Semiring.mul_assoc, hh] at a
  rw [sv, val_mul h (Q + 2), cast_nat_pow, Semiring.mul_assoc (val h (Q + 2)), hh, val_add,
    show val h 2 = 2 * h by unfold val; rw [show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2]] at b
  constructor <;> grind

/-- k log 2 -/
theorem log_multiple {h : K} (u : Unit128 h) (k : Int) :
    -h ≤ (((if k < 0 then -((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int)) : Int) : K) * h - (k : K) * tableL ∧
    (((if k < 0 then -((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int)) : Int) : K) * h - (k : K) * tableL ≤ h := by
  have o := u.one
  have p := pow_pos (K := K) 64
  generalize hn : k.natAbs = n
  have tl : ((n : Int) : K) * tableL * 2 ^ 64 = val h (n * logTwo) := by
    have c : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(128 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(128 : Nat) : Int) * 2 ^ 128 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableL val
    rw [Int.natCast_mul n, Ring.intCast_mul, ← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (n * logTwo) (2 ^ 64))
  have b := val_mono u (show n * logTwo ≤ (n * logTwo / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  generalize n * logTwo / 2 ^ 64 = H at *
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  have e : ((H : Int) : K) * h = val h H := rfl
  split
  · rw [show (k : K) = -((n : Int) : K) by rw [← Ring.intCast_neg]; congr 1; omega, Ring.intCast_neg]
    constructor <;> grind
  · rw [show (k : K) = ((n : Int) : K) by congr 1; omega]
    constructor <;> grind

/-- The errors together: m = A / 2^128, E = e^t, P and z the numbers computed for E / 4 and m E / 4, and S = e^s. -/
theorem log_errors {e : K → K} (he : IsExp e) (ar : Archimedean K) {h m E P z s r q : K} (hp : 0 < h) (hh : 340282366920938463463374607431768211456 * h = 1)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (p1 : -(50 * h) ≤ 4 * P - E) (p2 : 4 * P - E ≤ 50 * h) (n1 : m * P - 3 * h ≤ z) (n2 : z ≤ m * P)
    (hs : m * E = e s * r) (r1 : 1 - 2 * h ≤ r) (r2 : r ≤ 1 + 2 * h) (d1 : -(1 / 70368744177664) ≤ z - 1 / 4) (d2 : z - 1 / 4 ≤ 1 / 70368744177664)
    (q1 : q / 2 ≤ (z - 1 / 4) * (z - 1 / 4)) (q2 : (z - 1 / 4) * (z - 1 / 4) ≤ q / 2 + h) :
    -(78 * h) ≤ 4 * (z - 1 / 4) - 4 * q - s ∧ 4 * (z - 1 / 4) - 4 * q - s ≤ 78 * h := by
  -- what is needed of the size of h
  have h1 : h ≤ 1 / 1000000 := by grind
  have h2 : 1 / 70368744177664 * 4 + 66 * h ≤ 1 / 8796093022208 := by grind
  have cube : 2 * (1 / 8796093022208 * (1 / 8796093022208) * (1 / 8796093022208)) = h := by grind
  clear hh
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left (show E - 50 * h ≤ 4 * P by grind) m0
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left (show 4 * P ≤ E + 50 * h by grind) m0
  have a3 := OrderedRing.mul_le_mul_of_nonneg_right m1 (Std.le_of_lt hp)
  have w1 : -(62 * h) ≤ 4 * z - m * E := by grind
  have w2 : 4 * z - m * E ≤ 62 * h := by grind
  rw [hs] at w1 w2
  have S0 := exp_pos he s
  obtain ⟨d', hd⟩ : ∃ d', d' = e s - 1 := ⟨_, rfl⟩
  generalize hS : e s = S at *
  clear a1 a2 a3 hs p1 p2 n1 n2 m0 m1
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left r1 (Std.le_of_lt S0)
  have b2 := OrderedRing.mul_le_mul_of_nonneg_left r2 (Std.le_of_lt S0)
  have b3 := OrderedRing.mul_le_mul_of_nonneg_left (show h ≤ 1 / 1000000 from h1) (Std.le_of_lt S0)
  have S2 : S ≤ 2 := by grind
  have b4 := OrderedRing.mul_le_mul_of_nonneg_right S2 (Std.le_of_lt hp)
  obtain ⟨d, hz⟩ : ∃ d, d = 4 * (z - 1 / 4) := ⟨_, rfl⟩
  have c1 : -(66 * h) ≤ d' - d := by grind
  have c2 : d' - d ≤ 66 * h := by grind
  clear b1 b2 b3 b4 w1 w2 r1 r2 S2 S0
  have l1 : -(1 / 8796093022208) ≤ d' := by grind
  have l2 : d' ≤ 1 / 8796093022208 := by grind
  have k := log_small he ar (s := s) (d := d') (c := 1 / 8796093022208) (by grind) l1 l2 (by grind)
  have f := mul_bound (a := d' - d) (b := d' + d) (A := 66 * h) (B := 1 / 1000) c1 c2 (by grind) (by grind)
  have g : (d' - d) * (d' + d) = d' * d' - d * d := by grind
  rw [g] at f
  have dd : (z - 1 / 4) * (z - 1 / 4) = d * d / 16 := by grind
  rw [dd] at q1 q2
  rw [cube] at k
  rw [← hz]
  clear cube dd g hz h1 h2 hS hd l1 l2 d1 d2
  constructor <;> grind

/-- The number is near v = log x, whatever T is. -/
theorem guess_free {e : K → K} (he : IsExp e) (ar : Archimedean K) {h : K} (u : Unit128 h) {A : Nat} (hA : A ≤ 2 ^ 128) {k : Int}
    (hk : k.natAbs ≤ 2 ^ 20) {T : Nat} {z : Int} (r : logPart A k T = some z) {v : K} (hv : e v = val h A * 2 ^ k) :
    -(80 * h) ≤ (z : K) * h - v ∧ (z : K) * h - v ≤ 80 * h := by
  have o := u.one
  have hp := u.pos
  unfold logPart at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨ht, hd⟩ := g
  cases r
  obtain ⟨p1, p2, -, -⟩ := part_near he u ht
  obtain ⟨z1, z2⟩ := zpow_near he u k (by omega)
  have n := high_near u A (expPart T)
  have A0 := val_nonneg u A
  have A1 := val_mono u hA
  rw [val_all u] at A1
  have es := he.add (v + val h T - (k : K) * tableL) ((k : K) * tableL)
  rw [show v + val h T - (k : K) * tableL + (k : K) * tableL = v + val h T by grind, he.add, hv] at es
  have q := zpow_pos (K := K) k
  have qi : (2 : K) ^ k * 2 ^ (-k) = 1 := by rw [← Field.zpow_add two_ne, Int.add_right_neg, Field.zpow_zero]
  have qp := zpow_pos (K := K) (-k)
  have r1 := OrderedRing.mul_le_mul_of_nonneg_right z1 (Std.le_of_lt qp)
  have r2 := OrderedRing.mul_le_mul_of_nonneg_right z2 (Std.le_of_lt qp)
  have es : val h A * e (val h T) = e (v + val h T - (k : K) * tableL) * (e ((k : K) * tableL) * 2 ^ (-k)) := by grind
  rw [show (2 : K) ^ k * (1 - 2 * h) * 2 ^ (-k) = 1 - 2 * h by grind] at r1
  rw [show (2 : K) ^ k * (1 + 2 * h) * 2 ^ (-k) = 1 + 2 * h by grind] at r2
  have dv : (((high A (expPart T) : Nat) - 2 ^ 126 : Int) : K) * h = val h (high A (expPart T)) - 1 / 4 := by
    rw [Ring.intCast_sub, cast_pow]; unfold val; grind
  have sq := square_near u hd
  have kl := log_multiple u k
  generalize (if k < 0 then -((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo / 2 ^ 64 : Nat) : Int)) = H at *
  have dl : ((high A (expPart T) : Nat) - 2 ^ 126 : Int) ≤ 2 ^ 82 ∧ -2 ^ 82 ≤ ((high A (expPart T) : Nat) - 2 ^ 126 : Int) := by omega
  have e1 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) dl.1) (Std.le_of_lt hp)
  have e2 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) dl.2) (Std.le_of_lt hp)
  rw [Ring.intCast_neg, cast_pow] at e2
  rw [cast_pow] at e1
  have hh : 340282366920938463463374607431768211456 * h = 1 := by grind
  rw [show (2 : K) ^ 82 * h = 1 / 70368744177664 by grind] at e1
  rw [show -(2 : K) ^ 82 * h = -(1 / 70368744177664) by grind] at e2
  generalize ((high A (expPart T) : Nat) - 2 ^ 126 : Int) = D at *
  generalize D.natAbs / 2 ^ 30 * (D.natAbs / 2 ^ 30) / 2 ^ 67 = Q at *
  have goal : ((H - (T : Int) + 4 * (D - (Q : Int)) : Int) : K) * h = (H : K) * h - val h T + 4 * ((D : K) * h) - 4 * val h Q := by
    rw [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_sub, show ((4 : Int) : K) = 4 from Ring.intCast_ofNat 4]
    unfold val; grind
  rw [goal]
  rw [dv] at sq e1 e2 ⊢
  have all := log_errors he ar hp hh A0 A1 p1 p2 n.1 n.2 es r1 r2 e2 e1 sq.1 sq.2
  clear goal dv sq e1 e2 es r1 r2 z1 z2 n p1 p2 A0 A1 q qi qp hh o hv
  constructor <;> grind

/-! ### log x -/

theorem log_near_quick {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {m : Nat} (hm : 0 < m) {f p : Int} {c : Ball}
    (r : quickLog m f p = some c) : Holds (ln (((m : Int) : K) * 2 ^ f)) c := by
  have pos : 0 < ((m : Int) : K) * 2 ^ f := by
    have := lt_cast (K := K) (show (0 : Int) < m by omega)
    rw [Ring.intCast_zero] at this
    exact mul_pos this (zpow_pos f)
  unfold quickLog at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, lm, -, -, hk, -⟩ := g
  split at r
  case h_2 => cases r
  next z hz =>
  cases r
  have u := unit128 (K := K)
  generalize hu : (2 : K) ^ (-(128 : Nat) : Int) = h at u
  have l0 := len_nonneg m
  have hA : m * 2 ^ (128 - len m).toNat ≤ 2 ^ 128 := by
    have := Nat.mul_le_mul_right (2 ^ (128 - len m).toNat) (Nat.le_of_lt (lt_len m))
    rw [← Nat.pow_add, show (len m).toNat + (128 - len m).toNat = 128 by omega] at this
    exact this
  have hv : e (ln (((m : Int) : K) * 2 ^ f)) = val h (m * 2 ^ (128 - len m).toNat) * 2 ^ (len m + f) := by
    rw [hl _ pos, val_mul, cast_nat_pow]
    unfold val
    rw [← hu, ← Field.zpow_natCast]
    have a : (2 : K) ^ (-(128 : Nat) : Int) * 2 ^ (((128 - len m).toNat : Nat) : Int) * 2 ^ (len m + f) = 2 ^ f := by
      rw [← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    rw [← a]; grind
  have n := guess_free he ar u hA hk hz hv
  unfold Holds
  dsimp only
  rw [show (-128 : Int) = (-(128 : Nat) : Int) by rfl, hu, Ring.intCast_sub, Ring.intCast_add, show (((80 : Nat) : Int) : K) = 80 from Ring.intCast_ofNat 80]
  constructor <;> grind

/-- **The ball of `log` holds log x**, for each x in the ball it was given; and all these are above 0. -/
theorem log_sound {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {x : K} {a c : Ball} {p : Int} (hp : 0 < p)
    (hx : Holds x a) (r : log a p = .ok c) : 0 < x ∧ Holds (ln x) c := by
  unfold log at r
  split at r
  · cases r
  split at r
  · cases r
  next h1 =>
  split at r
  · split at r
    · next z hz =>
      obtain ⟨y, hy, r⟩ := bind_ok r
      have n := log_near_quick he ar hl (by omega) hz
      rw [show ((a.m.toNat : Nat) : Int) = a.m by omega] at n
      exact logRest_sound he ar hl h1 hx (round_sound n hy) r
    · exact logLong_sound he ar hl hp hx r
  · exact logLong_sound he ar hl hp hx r

end
end Edoxa.Ball
