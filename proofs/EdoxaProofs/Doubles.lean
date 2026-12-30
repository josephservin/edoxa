import EdoxaProofs.Ball
/-
The transform with doubles (edoxac/runtime/transform_fp.h): it makes no error of rounding.

`Rounds` says what is used of the arithmetic of the processor: a relative error of 2^-53, whole numbers up to 2^53 without error, also
times a power of 2, and one rounding for a fused multiply-add. The program is written once, for any arithmetic (`Ops`), and is run with
doubles and with whole numbers of any size, which are neither rounded nor reduced. `Is p M x z` says that the double x is a whole number
of at most M which is z modulo p. The arrays are functions, and the steps that the program does in vectors are written like the others.

* `reduce_is`, `mul_is`    the results are at most 1/2 p and (1/2 + 3/16 |a|) p, and a little more
* `forward_is`             forward no number is above 4.6 p
* `backward_is`            backward none is above 2 p, or 8 p after the last step
* `coefficients_is`        **what comes out is what the program with whole numbers gives, modulo p**
* `digits_right`           u, v and w of `join` are those of the coefficient, and w is not negative
* `carryStep_right`, `joined_right`   the sums with words lose nothing, and the limbs are those of the product
* `coefficient_small`      with at most 2^19 limbs in the shorter number a coefficient is small enough
* `product_right`          **all together**

Not proved, but a hypothesis of `product_right`: that the program with whole numbers gives the coefficients of the product, modulo p. This
is the algebra of the transform, with the roots of unity.
-/
namespace Edoxa.Doubles
open Lean.Grind Edoxa.Ball

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- |x| <= y. -/
def Within (y x : K) : Prop := -y ≤ x ∧ x ≤ y

/-- What is used of the arithmetic of the processor: `rnd` gives the double next to a number, `rint` the next whole number, and
e = 2^-53 is the relative error. -/
structure Rounds (e : K) (rnd : K → K) (rint : K → Int) : Prop where
  unit : e * 9007199254740992 = 1
  near : ∀ x y : K, 1 ≤ y * 1125899906842624 → y * e * e * e ≤ 1 → Within y x → Within (y * e) (rnd x - x)
  exact : ∀ (n : Int) (k : Nat), -9007199254740992 ≤ n → n ≤ 9007199254740992 → k ≤ 32 → rnd ((n : K) * (2 : K) ^ k) = (n : K) * (2 : K) ^ k
  whole : ∀ n : Int, ∃ m : Int, rnd (n : K) = (m : K)
  half : ∀ x : K, x - 1 / 2 ≤ ((rint x : Int) : K) ∧ ((rint x : Int) : K) ≤ x + 1 / 2

variable {e : K} {rnd : K → K} {rint : K → Int}

theorem Rounds.int (R : Rounds e rnd rint) (n : Int) (h : -9007199254740992 ≤ n) (h' : n ≤ 9007199254740992) : rnd (n : K) = (n : K) := by
  have := R.exact n 0 h h' (by omega)
  rwa [Semiring.pow_zero, Semiring.mul_one] at this

theorem Within.mul {A B a b : K} (h : Within A a) (g : Within B b) : Within (A * B) (a * b) := mul_bound h.1 h.2 g.1 g.2

theorem Within.add {A B a b : K} (h : Within A a) (g : Within B b) : Within (A + B) (a + b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨g1, g2⟩ := g; constructor <;> grind
theorem Within.neg {A a : K} (h : Within A a) : Within A (-a) := by
  obtain ⟨h1, h2⟩ := h; constructor <;> grind
theorem Within.sub {A B a b : K} (h : Within A a) (g : Within B b) : Within (A + B) (a - b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨g1, g2⟩ := g; constructor <;> grind

theorem Within.of_mul {y x p : K} (hp : 0 < p) (h : Within (y * p) (x * p)) : Within y x :=
  ⟨le_of_mul hp (by have := h.1; grind), le_of_mul hp h.2⟩

/-- The primes, just below 2^50. -/
def Prime50 (p : Int) : Prop := 1125899906842624 - 8589934592 ≤ p ∧ p ≤ 1125899906842624 - 2147483648

/-- h / p, by the product with the rounded 1 / p, rounded to a whole number. -/
def quotient (rnd : K → K) (rint : K → Int) (p : Int) (h : K) : Int := rint (rnd (h * rnd (1 / (p : K))))

theorem prime_cast {p : Int} (hp : Prime50 p) : (1125891316908032 : K) ≤ (p : K) ∧ (p : K) ≤ 1125897759358976 := by
  have a := le_cast (K := K) hp.1
  have b := le_cast (K := K) hp.2
  rw [Ring.intCast_sub] at a b
  have c : ((1125899906842624 : Int) : K) = 1125899906842624 := Ring.intCast_ofNat _
  have d : ((8589934592 : Int) : K) = 8589934592 := Ring.intCast_ofNat _
  have f : ((2147483648 : Int) : K) = 2147483648 := Ring.intCast_ofNat _
  rw [c, d] at a; rw [c, f] at b
  constructor <;> grind

/-- The error of the quotient. -/
theorem quotient_near (R : Rounds e rnd rint) {p : Int} (hp : Prime50 p) {h A : K} (hh : Within A h) (A1 : 1 ≤ A) (A2 : A * e * e ≤ 1) :
    Within ((p : K) + (4 + 2 * e) * A * e) (2 * (h - (quotient rnd rint p h : K) * (p : K))) := by
  obtain ⟨q1, q2⟩ := prime_cast (K := K) hp
  have eu := R.unit
  have e0 : 0 < e := by grind
  unfold quotient
  generalize hP : (p : K) = P at q1 q2 ⊢
  have P0 : 0 < P := by grind
  have i1 : 1 / P * P = 1 := Field.div_mul_cancel (by grind)
  generalize 1 / P = i at i1 ⊢
  have i0 : 0 < i := by
    apply Classical.byContradiction; intro c
    have := OrderedRing.mul_nonneg (show 0 ≤ -i by grind) (show 0 ≤ P by grind)
    grind
  have i2 : i ≤ 1 := by
    apply le_of_mul P0; grind
  have i3 : 1 ≤ i * 1125899906842624 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ i by grind) (show 0 ≤ 1125899906842624 - P by grind)
    grind
  have small : i * e * e * e ≤ 1 := by
    have a := Within.mul (A := 1) (B := 1) (a := i) (b := e) ⟨by grind, i2⟩ ⟨by grind, by grind⟩
    have b := Within.mul a (Within.mul (A := 1) (B := 1) (a := e) (b := e) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩)
    have := b.2; grind
  have a := R.near i i i3 small ⟨by grind, by grind⟩
  generalize rnd i = I at a ⊢
  -- I p is 1, but for e
  have w : Within e (I * P - 1) := by
    have := Within.mul a (Within.mul (A := P) (B := 1) (a := P) (b := 1) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩)
    constructor <;> have h1 := this.1 <;> have h2 := this.2 <;> grind
  have hw := Within.mul hh w
  have Y1 := OrderedRing.mul_nonneg (show 0 ≤ A - 1 by grind) (show 0 ≤ e by grind)
  have z : Within (A * (1 + e) * i) (h * I) := by
    apply Within.of_mul P0
    have e1 : A * (1 + e) * i * P = A + A * e := by rw [Semiring.mul_assoc, i1]; grind
    have e2 : h * I * P = h + h * (I * P - 1) := by grind
    rw [e1, e2]
    exact hh.add hw
  have Y2 := OrderedRing.mul_nonneg (show 0 ≤ A * (1 + e) - 1 by grind) (show 0 ≤ i by grind)
  have Y3 : A * (1 + e) * i * e * e * e ≤ 1 := by
    have a := Within.mul (A := 1) (B := 1) (a := A * e * e) (b := i)
      ⟨by have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ e by grind)) (show 0 ≤ e by grind); grind, A2⟩ ⟨by grind, i2⟩
    have b := Within.mul a (Within.mul (A := 2) (B := 1 / 2) (a := 1 + e) (b := e) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩)
    have := b.2; grind
  have t := R.near (h * I) (A * (1 + e) * i) (by grind) Y3 z
  generalize rnd (h * I) = T at t ⊢
  have t' := Within.mul t (B := P) (b := P) ⟨by grind, by grind⟩
  have q := R.half T
  generalize ((rint T : Int) : K) = Q at q ⊢
  have q' := Within.mul (A := 1 / 2) (B := P) (a := T - Q) (b := P) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
  have e1 : A * (1 + e) * i * e * P = (A + A * e) * e := by
    rw [show A * (1 + e) * i * e * P = A * (1 + e) * e * (i * P) by grind, i1]; grind
  rw [e1] at t'
  have g := ((hw.neg.add t'.neg).add q')
  have g' := g.add g
  rw [show (P : K) + (4 + 2 * e) * A * e = A * e + (A + A * e) * e + 1 / 2 * P + (A * e + (A + A * e) * e + 1 / 2 * P) by grind,
    show 2 * (h - Q * P) = -(h * (I * P - 1)) + -((T - h * I) * P) + (T - Q) * P + (-(h * (I * P - 1)) + -((T - h * I) * P) + (T - Q) * P) by grind]
  exact g'

/-! ### The operations -/

/-- `reduce`, with one fused multiply-add. -/
def reduce (rnd : K → K) (rint : K → Int) (p : Int) (a : K) : K := rnd (a - (quotient rnd rint p a : K) * (p : K))

/-- `mul`: the rounded product less q p, less the error of the product. -/
def mul (rnd : K → K) (rint : K → Int) (p : Int) (a b : K) : K :=
  let h := rnd (a * b)
  rnd (rnd (h - (quotient rnd rint p h : K) * (p : K)) - rnd (h - a * b))

/-- The double x is a whole number, at most M, and stands for z modulo p. -/
def Is (p M : Int) (x : K) (z : Int) : Prop := ∃ r j : Int, x = (r : K) ∧ r = z + j * p ∧ -M ≤ r ∧ r ≤ M

theorem le_of_cast {a b : Int} (h : (a : K) ≤ (b : K)) : a ≤ b := by
  apply Classical.byContradiction; intro c
  have := lt_cast (K := K) (show b < a by omega)
  grind

/-- From a bound in K to one for whole numbers. -/
theorem to_int {x y : Int} {Y X : K} (hY : Y = (y : K)) (hX : X = (x : K)) (h : Within Y X) : -y ≤ x ∧ x ≤ y := by
  subst hY; subst hX
  exact ⟨by have := h.1; rw [← Ring.intCast_neg] at this; exact le_of_cast this, le_of_cast h.2⟩

theorem within_cast {r M : Int} (h : -M ≤ r) (h' : r ≤ M) : Within (M : K) (r : K) :=
  ⟨by rw [← Ring.intCast_neg]; exact le_cast h, le_cast h'⟩

theorem Within.mono {A B x : K} (h : Within A x) (g : A ≤ B) : Within B x := by
  obtain ⟨h1, h2⟩ := h; constructor <;> grind

theorem mono_mul {A B c : K} (h : A ≤ B) (hc : 0 ≤ c) : A * c ≤ B * c := OrderedRing.mul_le_mul_of_nonneg_right h hc

theorem reduce_is (R : Rounds e rnd rint) {p : Int} (hp : Prime50 p) {M N : Int} {x : K} {z : Int} (h : Is p M x z)
    (M1 : 1 ≤ M) (M2 : M ≤ 18446744073709551616) (hN : p * 9007199254740992 + 5 * M ≤ 2 * N * 9007199254740992) (N2 : N ≤ 9007199254740992) :
    Is p N (reduce rnd rint p x) z := by
  obtain ⟨r, j, rfl, rj, r1, r2⟩ := h
  have eu := R.unit
  have m1 := le_cast (K := K) M1
  have m2 := le_cast (K := K) M2
  have o1 : ((1 : Int) : K) = 1 := Ring.intCast_ofNat _
  have o2 : ((18446744073709551616 : Int) : K) = 18446744073709551616 := Ring.intCast_ofNat _
  have o3 : ((9007199254740992 : Int) : K) = 9007199254740992 := Ring.intCast_ofNat _
  have o4 : ((5 : Int) : K) = 5 := Ring.intCast_ofNat _
  have o5 : ((2 : Int) : K) = 2 := Ring.intCast_ofNat _
  rw [o1] at m1; rw [o2] at m2
  have e0 : 0 ≤ e := by grind
  have Me : (M : K) * e ≤ 2048 := by have := mono_mul m2 e0; grind
  have near := quotient_near R hp (within_cast (K := K) r1 r2) m1 (by have := mono_mul Me e0; grind)
  unfold reduce
  generalize quotient rnd rint p (r : K) = q at near ⊢
  have eq : (r : K) - (q : K) * (p : K) = ((r - q * p : Int) : K) := by rw [Ring.intCast_sub, Ring.intCast_mul]
  have w := Within.mul near (B := 9007199254740992) (b := 9007199254740992) ⟨by grind, by grind⟩
  have w' := w.mono (B := ((p * 9007199254740992 + 5 * M : Int) : K)) (by
    rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, o3, o4]
    have : (4 + 2 * e) * (M : K) * e * 9007199254740992 = (4 + 2 * e) * (M : K) := by
      rw [show (4 + 2 * e) * (M : K) * e * 9007199254740992 = (4 + 2 * e) * (M : K) * (e * 9007199254740992) by grind, eu]; grind
    rw [Semiring.right_distrib, this]
    have := mono_mul (show 2 * e ≤ 1 by grind) (show 0 ≤ (M : K) by grind)
    grind)
  have b := to_int (x := 2 * (r - q * p) * 9007199254740992) rfl (by rw [Ring.intCast_mul, Ring.intCast_mul, o3, o5, eq]) w'
  rw [eq, R.int _ (by omega) (by omega)]
  exact ⟨r - q * p, j - q, rfl, by rw [rj, Int.sub_mul]; omega, by omega, by omega⟩

theorem regroup (e Y a b : K) : (4 + 2 * e) * (Y * (1 + e)) * e * a * b = (4 + 2 * e) * (1 + e) * b * Y * (e * a) := by grind

theorem mul_is (R : Rounds e rnd rint) {p : Int} (hp : Prime50 p) {A B N : Int} {a b : K} {x y : Int} (ha : Is p A a x) (hb : Is p B b y)
    (A1 : 1 ≤ A) (A2 : A ≤ 9007199254740992) (B1 : 1 ≤ B) (B2 : 2 * B ≤ p + 10) (hN : 8 * p + 3 * A ≤ 16 * N) (N2 : N ≤ 9007199254740992) :
    Is p N (mul rnd rint p a b) (x * y) := by
  obtain ⟨r, j, rfl, rj, r1, r2⟩ := ha
  obtain ⟨s, k, rfl, sk, s1, s2⟩ := hb
  have eu := R.unit
  have e0 : 0 ≤ e := by grind
  have o1 : ((1 : Int) : K) = 1 := Ring.intCast_ofNat _
  have o2 : ((5070602400912917605986812821504 : Int) : K) = 5070602400912917605986812821504 := Ring.intCast_ofNat _
  have o3 : ((9007199254740992 : Int) : K) = 9007199254740992 := Ring.intCast_ofNat _
  have o4 : ((6000001 : Int) : K) = 6000001 := Ring.intCast_ofNat _
  have o5 : ((2 : Int) : K) = 2 := Ring.intCast_ofNat _
  have o6 : ((1000000 : Int) : K) = 1000000 := Ring.intCast_ofNat _
  obtain ⟨p1, p2⟩ := hp
  -- the product, at most Y
  have ab : (r : K) * (s : K) = ((r * s : Int) : K) := by rw [Ring.intCast_mul]
  have Y1 : 1 ≤ A * B := by have := Int.mul_le_mul_of_nonneg_left B1 (show 0 ≤ A by omega); omega
  have Y2 : A * B ≤ 5070602400912917605986812821504 := by
    have := Int.mul_le_mul A2 (show B ≤ 562949953421312 by omega) (by omega) (by omega); omega
  have Y3 : A * B * 6000001 * 2 ≤ A * 6000001 * (p + 10) := by
    have := Int.mul_le_mul_of_nonneg_left B2 (show 0 ≤ A * 6000001 by omega); grind
  have Y4 : A * 6000001 * (p + 10) ≤ A * (3 * 1125899906842624 * 2 * 1000000) := by
    rw [Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have w := (within_cast (K := K) r1 r2).mul (within_cast (K := K) s1 s2)
  rw [ab, ← Ring.intCast_mul] at w
  have c1 := le_cast (K := K) Y1
  have c2 := le_cast (K := K) Y2
  rw [o1] at c1; rw [o2] at c2
  unfold mul
  simp only [ab]
  generalize hY : A * B = Y at *
  generalize hv : r * s = v at *
  have Ye : (Y : K) * e ≤ 562949953421312 := by have := mono_mul c2 e0; grind
  have near := R.near (v : K) (Y : K) (by grind) (by
    have t : (Y : K) * e * e ≤ 1 := by have := mono_mul Ye e0; grind
    have := mono_mul t e0; grind) w
  obtain ⟨m, hm⟩ := R.whole v
  rw [hm] at near ⊢
  have ye0 : 0 ≤ (Y : K) * e := OrderedRing.mul_nonneg (by grind) e0
  have hh : Within ((Y : K) * (1 + e)) (m : K) := by
    have := w.add near
    rw [show (v : K) + ((m : K) - (v : K)) = (m : K) by grind] at this
    exact this.mono (by grind)
  have qn := quotient_near R ⟨p1, p2⟩ hh (by grind) (by
    have a := mono_mul Ye e0
    have c := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ye0 e0) (show 0 ≤ 1 - e by grind)
    grind)
  generalize quotient rnd rint p (m : K) = q at qn ⊢
  have eq : (m : K) - (q : K) * (p : K) = ((m - q * p : Int) : K) := by rw [Ring.intCast_sub, Ring.intCast_mul]
  have eq' : (m : K) - (v : K) = ((m - v : Int) : K) := by rw [Ring.intCast_sub]
  -- three bounds, all times 2^53 10^6
  have small : (4 + 2 * e) * ((Y : K) * (1 + e)) * e * 9007199254740992 * 1000000 ≤ 4000001 * (Y : K) := by
    rw [regroup, eu]
    have : (4 + 2 * e) * (1 + e) * 1000000 ≤ 4000001 := by
      have := mono_mul (show e ≤ 1 by grind) e0
      rw [show (4 + 2 * e) * (1 + e) * 1000000 = 4000000 + 6000000 * e + 2000000 * (e * e) by grind]
      grind
    have := mono_mul this (show 0 ≤ (Y : K) by grind)
    grind
  have t1 := (qn.mul (B := 9007199254740992) (b := 9007199254740992) ⟨by grind, by grind⟩).mul (B := 1000000) (b := 1000000) ⟨by grind, by grind⟩
  have t2 := near.mul (B := 9007199254740992) (b := 9007199254740992) ⟨by grind, by grind⟩
  have u1 := t1.mono (B := ((p * 9007199254740992 * 1000000 + 4000001 * Y : Int) : K)) (by
    rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, o3, o6, show ((4000001 : Int) : K) = 4000001 from Ring.intCast_ofNat _]
    grind)
  have u2 := t2.mono (B := ((Y : Int) : K)) (by rw [Semiring.mul_assoc, eu]; grind)
  have b1 := to_int (x := 2 * (m - q * p) * 9007199254740992 * 1000000) rfl (by
    rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, o3, o5, o6, eq]) u1
  have b2 := to_int (x := (m - v) * 9007199254740992) rfl (by rw [Ring.intCast_mul, o3, eq']) u2
  rw [eq, eq', R.int (m - q * p) (by omega) (by omega), R.int (m - v) (by omega) (by omega),
    ← Ring.intCast_sub, R.int _ (by omega) (by omega)]
  refine ⟨m - q * p - (m - v), j * y + r * k - q, rfl, ?_, by omega, by omega⟩
  rw [← hv, sk]
  have : r * (y + k * p) = (x + j * p) * y + r * k * p := by rw [← rj]; grind
  grind

theorem Is.mono {p M N : Int} {x : K} {z : Int} (h : Is p M x z) (g : M ≤ N) : Is p N x z := by
  obtain ⟨r, j, e, f, a, b⟩ := h
  exact ⟨r, j, e, f, by omega, by omega⟩

theorem add_is (R : Rounds e rnd rint) {p M N S : Int} {x y : K} {a b : Int} (h : Is p M x a) (g : Is p N y b)
    (hS : M + N ≤ S) (S2 : M + N ≤ 9007199254740992) : Is p S (rnd (x + y)) (a + b) := by
  obtain ⟨r, j, rfl, rj, r1, r2⟩ := h
  obtain ⟨s, k, rfl, sk, s1, s2⟩ := g
  rw [← Ring.intCast_add, R.int _ (by omega) (by omega)]
  exact ⟨r + s, j + k, rfl, by rw [Int.add_mul]; omega, by omega, by omega⟩

theorem neg_is {p M : Int} {x : K} {a : Int} (h : Is p M x a) : Is p M (-x) (-a) := by
  obtain ⟨r, j, rfl, rj, r1, r2⟩ := h
  exact ⟨-r, -j, by rw [Ring.intCast_neg], by rw [Int.neg_mul]; omega, by omega, by omega⟩

theorem sub_is (R : Rounds e rnd rint) {p M N S : Int} {x y : K} {a b : Int} (h : Is p M x a) (g : Is p N y b)
    (hS : M + N ≤ S) (S2 : M + N ≤ 9007199254740992) : Is p S (rnd (x - y)) (a - b) := by
  have := add_is R h (neg_is g) hS S2
  rwa [show x + -y = x - y by grind, show a + -b = a - b by omega] at this
end

/-! ### The program -/

/-- The arithmetic of the transform. -/
structure Ops (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  red : α → α

/-- Whole numbers, without any rounding or reducing. -/
def ints : Ops Int := ⟨(· + ·), (· - ·), (· * ·), id⟩

section
variable {α : Type} (o : Ops α)

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

def Four.at (s : Four α) (q : Nat) : α := if q = 0 then s.a else if q = 1 then s.b else if q = 2 then s.c else s.d

/-- `after`, and `stepForward`; i is a root of the order 4. -/
def after (i : α) (x : Four α) : Four α :=
  let e := o.add x.a x.c
  let g := o.sub x.a x.c
  let s := o.add x.b x.d
  let t := o.mul (o.sub x.b x.d) i
  ⟨o.add e s, o.sub e s, o.add g t, o.sub g t⟩
def stepForward (i y z yz : α) (x : Four α) : Four α := after o i ⟨o.red x.a, o.mul x.b z, o.mul x.c y, o.mul x.d yz⟩

/-- `before`, and `stepBackward`. -/
def before (i : α) (x : Four α) : Four α :=
  let e := o.add x.a x.b
  let g := o.sub x.a x.b
  let s := o.add x.c x.d
  let t := o.mul (o.sub x.c x.d) i
  ⟨o.add e s, o.sub g t, o.sub e s, o.add g t⟩
def stepBackward (i y z yz : α) (x : Four α) : Four α :=
  let r := before o i x
  ⟨o.red r.a, o.mul r.b z, o.mul r.c y, o.mul r.d yz⟩

/-- `quarters`, for 4 h numbers. -/
def quarters (h : Nat) (step : Four α → Four α) (a : Nat → α) (i : Nat) : α :=
  (step ⟨a (i % h), a (h + i % h), a (2 * h + i % h), a (3 * h + i % h)⟩).at (i / h)

/-- `Plan::forward` of 2^m numbers, at the root k. The last steps, which the program does in vectors, are the same as the others. -/
def forward (i : α) (roots : Nat → α) : Nat → Nat → Bool → (Nat → α) → Nat → α
  | 0, _, _, a => a
  | 1, k, _, a => fun j =>
    let u := o.red (a 0)
    let v := o.mul (a 1) (roots k)
    if j = 0 then o.add u v else o.sub u v
  | m + 2, k, first, a =>
    let y := roots k
    let z := roots (2 * k)
    let b := quarters (2 ^ m) (if first then after o i else stepForward o i y z (o.red (o.mul y z))) a
    fun j => forward i roots m (4 * k + j / 2 ^ m) false (fun l => b (j / 2 ^ m * 2 ^ m + l)) (j % 2 ^ m)

/-- `Plan::backward`; `inv k` is `inverseRoot(k)`. -/
def backward (i : α) (inv : Nat → α) : Nat → Nat → Bool → (Nat → α) → Nat → α
  | 0, _, _, a => a
  | 1, k, _, a => fun j =>
    if j = 0 then o.red (o.add (a 0) (a 1)) else o.mul (o.sub (a 0) (a 1)) (inv k)
  | m + 2, k, last, a =>
    let b := fun j => backward i inv m (4 * k + j / 2 ^ m) false (fun l => a (j / 2 ^ m * 2 ^ m + l)) (j % 2 ^ m)
    let y := inv k
    let z := inv (2 * k)
    quarters (2 ^ m) (if last then before o i else stepBackward o i y z (o.red (o.mul y z))) b

/-- The numbers that a `Plan` holds. -/
structure Table (α : Type) where
  i : α
  roots : Nat → α
  inv : Nat → α
  c : α
  w : Nat → α
  ww : Nat → α
  s : α
  s1 : α
  s2 : α
  x : Nat → α
  xx : Nat → α

/-- The first step of `Plan::forward(a)` for 3 h numbers. -/
def threeForward (t : Table α) (h : Nat) (a : Nat → α) (j : Nat) : α :=
  let l := j % h
  let u := a l
  let v := a (h + l)
  let r := a (2 * h + l)
  let d := o.mul (o.sub v r) t.c
  if j / h = 0 then o.add (o.add u v) r
  else if j / h = 1 then o.mul (o.add (o.sub u r) d) (t.w l)
  else o.mul (o.sub (o.sub u v) d) (t.ww l)

/-- The last step of `Plan::backward(a)` for them, with the factor 1 / n. -/
def threeBackward (t : Table α) (h : Nat) (b : Nat → α) (j : Nat) : α :=
  let l := j % h
  let u := o.red (o.mul (b l) t.s)
  let v := o.mul (o.mul (b (h + l)) (t.x l)) t.s1
  let r := o.mul (o.mul (b (2 * h + l)) (t.xx l)) t.s2
  let d := o.mul (o.sub v r) t.c
  if j / h = 0 then o.red (o.add (o.add u v) r)
  else if j / h = 1 then o.red (o.sub (o.sub u v) d)
  else o.red (o.add (o.sub u r) d)

/-- `Plan::forward(a)`, for 2^m or, if `three`, 3 * 2^m numbers. -/
def forwardAll (t : Table α) (m : Nat) (three : Bool) (a : Nat → α) : Nat → α :=
  let h := 2 ^ m
  let b := if three then threeForward o t h a else a
  fun j => forward o t.i t.roots m 0 (!three || j / h != 0) (fun l => b (j / h * h + l)) (j % h)

/-- `Plan::backward(a)`. -/
def backwardAll (t : Table α) (m : Nat) (three : Bool) (a : Nat → α) : Nat → α :=
  let h := 2 ^ m
  let b := fun j => backward o t.i t.inv m 0 true (fun l => a (j / h * h + l)) (j % h)
  if three then threeBackward o t h b
  else fun j => o.mul (b j) t.s

/-- One limb, from its upper half times 2^32 and its lower half. -/
def split (high low : Nat → α) (j : Nat) : α := o.add (o.red (high j)) (low j)

/-- `product`, up to `join`: the coefficients modulo one of the primes. -/
def coefficients (t : Table α) (m : Nat) (three : Bool) (ah al bh bl : Nat → α) : Nat → α :=
  let x := forwardAll o t m three (split o ah al)
  let y := forwardAll o t m three (split o bh bl)
  backwardAll o t m three fun j => o.mul (x j) (o.red (y j))
end

/-! ### The program with doubles does what it does with whole numbers modulo p -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {e : K} {rnd : K → K} {rint : K → Int}

def doubles (rnd : K → K) (rint : K → Int) (p : Int) : Ops K :=
  ⟨fun x y => rnd (x + y), fun x y => rnd (x - y), mul rnd rint p, reduce rnd rint p⟩

/-- "At most 1/2": the bound of what `reduce` gives. -/
local notation "H" p:max => (p + 9) / 2
/-- What `mul` gives for a number at most M. -/
local notation "T" p:max M:max => (8 * p + 3 * M + 15) / 16
/-- 4.6 -/
local notation "F" p:max => 46 * p / 10

def Is4 (p M : Int) (x : Four K) (z : Four Int) : Prop := Is p M x.a z.a ∧ Is p M x.b z.b ∧ Is p M x.c z.c ∧ Is p M x.d z.d

theorem Is4.at {p M : Int} {x : Four K} {z : Four Int} (h : Is4 p M x z) (q : Nat) : Is p M (x.at q) (z.at q) := by
  obtain ⟨a, b, c, d⟩ := h
  unfold Four.at
  split; exact a
  split; exact b
  split; exact c
  exact d

section
variable (R : Rounds e rnd rint) {p : Int} (hp : Prime50 p)
include R hp

theorem mulH {M : Int} {a b : K} {x y : Int} (ha : Is p M a x) (hb : Is p (H p) b y) (M1 : 1 ≤ M) (M2 : M ≤ 8 * p) :
    Is p (T p M) ((doubles rnd rint p).mul a b) (ints.mul x y) := by
  have := hp.1; have := hp.2
  exact mul_is R hp ha hb M1 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem redH {M : Int} {a : K} {x : Int} (ha : Is p M a x) (M1 : 1 ≤ M) (M2 : M ≤ 8 * p) :
    Is p (H p) ((doubles rnd rint p).red a) (ints.red x) := by
  have := hp.1; have := hp.2
  exact reduce_is R hp ha M1 (by omega) (by omega) (by omega)

theorem addH {M N : Int} {a b : K} {x y : Int} (ha : Is p M a x) (hb : Is p N b y) (S : M + N ≤ 8 * p) :
    Is p (M + N) ((doubles rnd rint p).add a b) (ints.add x y) := by
  have := hp.2
  exact add_is R ha hb (by omega) (by omega)

theorem subH {M N : Int} {a b : K} {x y : Int} (ha : Is p M a x) (hb : Is p N b y) (S : M + N ≤ 8 * p) :
    Is p (M + N) ((doubles rnd rint p).sub a b) (ints.sub x y) := by
  have := hp.2
  exact sub_is R ha hb (by omega) (by omega)

/-- The first step: numbers of at most 0.9. -/
theorem after_first {i : K} {i' : Int} (hi : Is p (H p) i i') {x : Four K} {z : Four Int} (h : Is4 p (9 * p / 10) x z) :
    Is4 p (F p) (after (doubles rnd rint p) i x) (after ints i' z) := by
  have := hp.1; have := hp.2
  obtain ⟨a, b, c, d⟩ := h
  have e := addH R hp a c (by omega)
  have g := subH R hp a c (by omega)
  have s := addH R hp b d (by omega)
  have t := mulH R hp (subH R hp b d (by omega)) hi (by omega) (by omega)
  exact ⟨(addH R hp e s (by omega)).mono (by omega), (subH R hp e s (by omega)).mono (by omega),
    (addH R hp g t (by omega)).mono (by omega), (subH R hp g t (by omega)).mono (by omega)⟩

theorem step_forward {i y z yz : K} {i' y' z' yz' : Int} (hi : Is p (H p) i i') (hy : Is p (H p) y y') (hz : Is p (H p) z z')
    (hyz : Is p (H p) yz yz') {x : Four K} {u : Four Int} (h : Is4 p (F p) x u) :
    Is4 p (F p) (stepForward (doubles rnd rint p) i y z yz x) (stepForward ints i' y' z' yz' u) := by
  have := hp.1; have := hp.2
  obtain ⟨a, b, c, d⟩ := h
  have a := redH R hp a (by omega) (by omega)
  have b := mulH R hp b hz (by omega) (by omega)
  have c := mulH R hp c hy (by omega) (by omega)
  have d := mulH R hp d hyz (by omega) (by omega)
  have e := addH R hp a c (by omega)
  have g := subH R hp a c (by omega)
  have s := addH R hp b d (by omega)
  have t := mulH R hp (subH R hp b d (by omega)) hi (by omega) (by omega)
  exact ⟨(addH R hp e s (by omega)).mono (by omega), (subH R hp e s (by omega)).mono (by omega),
    (addH R hp g t (by omega)).mono (by omega), (subH R hp g t (by omega)).mono (by omega)⟩

/-- Numbers of at most 2: then all sums are at most 8, which is less than 2^53. -/
theorem before_is {i : K} {i' : Int} (hi : Is p (H p) i i') {x : Four K} {z : Four Int} (h : Is4 p (2 * p) x z) :
    Is4 p (8 * p) (before (doubles rnd rint p) i x) (before ints i' z) := by
  have := hp.1; have := hp.2
  obtain ⟨a, b, c, d⟩ := h
  have e := addH R hp a b (by omega)
  have g := subH R hp a b (by omega)
  have s := addH R hp c d (by omega)
  have t := mulH R hp (subH R hp c d (by omega)) hi (by omega) (by omega)
  exact ⟨(addH R hp e s (by omega)).mono (by omega), (subH R hp g t (by omega)).mono (by omega),
    (subH R hp e s (by omega)).mono (by omega), (addH R hp g t (by omega)).mono (by omega)⟩

theorem step_backward {i y z yz : K} {i' y' z' yz' : Int} (hi : Is p (H p) i i') (hy : Is p (H p) y y') (hz : Is p (H p) z z')
    (hyz : Is p (H p) yz yz') {x : Four K} {u : Four Int} (h : Is4 p (2 * p) x u) :
    Is4 p (2 * p) (stepBackward (doubles rnd rint p) i y z yz x) (stepBackward ints i' y' z' yz' u) := by
  have := hp.1; have := hp.2
  obtain ⟨a, b, c, d⟩ := before_is R hp hi h
  exact ⟨(redH R hp a (by omega) (by omega)).mono (by omega), (mulH R hp b hz (by omega) (by omega)).mono (by omega),
    (mulH R hp c hy (by omega) (by omega)).mono (by omega), (mulH R hp d hyz (by omega) (by omega)).mono (by omega)⟩

/-- A product of roots is a root, at most 1/2 again: so are all of `makeRoots` and `powers`. -/
theorem root_is {y z : K} {y' z' : Int} (hy : Is p (H p) y y') (hz : Is p (H p) z z') :
    Is p (H p) ((doubles rnd rint p).red ((doubles rnd rint p).mul y z)) (ints.red (ints.mul y' z')) := by
  have := hp.1; have := hp.2
  exact redH R hp (mulH R hp hy hz (by omega) (by omega)) (by omega) (by omega)

omit R hp in
theorem quarters_is {M N : Int} {s : Four K → Four K} {s' : Four Int → Four Int} (hs : ∀ x z, Is4 p M x z → Is4 p N (s x) (s' z))
    (h : Nat) {a : Nat → K} {a' : Nat → Int} (ha : ∀ j, Is p M (a j) (a' j)) (j : Nat) :
    Is p N (quarters h s a j) (quarters h s' a' j) :=
  (hs _ _ ⟨ha _, ha _, ha _, ha _⟩).at _

/-- **Forward: all numbers are at most 4.6**, if those in front of the first step are at most 0.9. -/
theorem forward_is {i : K} {i' : Int} (hi : Is p (H p) i i') {roots : Nat → K} {roots' : Nat → Int}
    (hr : ∀ k, Is p (H p) (roots k) (roots' k)) (m : Nat) (k : Nat) (first : Bool) {a : Nat → K} {a' : Nat → Int}
    (ha : ∀ j, Is p (if first then 9 * p / 10 else F p) (a j) (a' j)) (j : Nat) :
    Is p (F p) (forward (doubles rnd rint p) i roots m k first a j) (forward ints i' roots' m k first a' j) := by
  have := hp.1; have := hp.2
  have ha' : ∀ j, Is p (F p) (a j) (a' j) := fun j => (ha j).mono (by split <;> omega)
  match m with
  | 0 => exact ha' j
  | 1 =>
    have u := redH R hp (ha' 0) (by omega) (by omega)
    have v := mulH R hp (ha' 1) (hr k) (by omega) (by omega)
    simp only [forward]
    split
    · exact (addH R hp u v (by omega)).mono (by omega)
    · exact (subH R hp u v (by omega)).mono (by omega)
  | m + 2 =>
    simp only [forward]
    apply forward_is hi hr m _ false
    intro l
    simp only [Bool.false_eq_true, ite_false]
    cases first with
    | true => exact quarters_is (fun _ _ h => after_first R hp hi h) _ ha _
    | false => exact quarters_is (fun _ _ h => step_forward R hp hi (hr _) (hr _) (root_is R hp (hr _) (hr _)) h) _ ha' _

/-- **Backward: all numbers are at most 2**, but at most 8 after the last step. -/
theorem backward_is {i : K} {i' : Int} (hi : Is p (H p) i i') {inv : Nat → K} {inv' : Nat → Int}
    (hr : ∀ k, Is p (H p) (inv k) (inv' k)) (m : Nat) (k : Nat) (last : Bool) {a : Nat → K} {a' : Nat → Int}
    (ha : ∀ j, Is p (2 * p) (a j) (a' j)) (j : Nat) :
    Is p (if last then 8 * p else 2 * p) (backward (doubles rnd rint p) i inv m k last a j) (backward ints i' inv' m k last a' j) := by
  have := hp.1; have := hp.2
  match m with
  | 0 => exact (ha j).mono (by split <;> omega)
  | 1 =>
    simp only [backward]
    refine Is.mono (M := 2 * p) ?_ (by split <;> omega)
    by_cases c : j = 0
    · simp only [c, ite_true]
      exact (redH R hp (addH R hp (ha 0) (ha 1) (by omega)) (by omega) (by omega)).mono (by omega)
    · simp only [c, ite_false]
      exact (mulH R hp (subH R hp (ha 0) (ha 1) (by omega)) (hr k) (by omega) (by omega)).mono (by omega)
  | m + 2 =>
    simp only [backward]
    have hb := fun j => backward_is hi hr m (4 * k + j / 2 ^ m) false (fun l => ha (j / 2 ^ m * 2 ^ m + l)) (j % 2 ^ m)
    simp only [Bool.false_eq_true, ite_false] at hb
    cases last with
    | true => exact quarters_is (fun _ _ h => before_is R hp hi h) _ hb _
    | false => exact quarters_is (fun _ _ h => step_backward R hp hi (hr _) (hr _) (root_is R hp (hr _) (hr _)) h) _ hb _

/-- The numbers of a plan: all are at most 1/2. -/
structure Table.Is (p : Int) (t : Table K) (t' : Table Int) : Prop where
  i : Doubles.Is p (H p) t.i t'.i
  roots : ∀ k, Doubles.Is p (H p) (t.roots k) (t'.roots k)
  inv : ∀ k, Doubles.Is p (H p) (t.inv k) (t'.inv k)
  c : Doubles.Is p (H p) t.c t'.c
  w : ∀ k, Doubles.Is p (H p) (t.w k) (t'.w k)
  ww : ∀ k, Doubles.Is p (H p) (t.ww k) (t'.ww k)
  s : Doubles.Is p (H p) t.s t'.s
  s1 : Doubles.Is p (H p) t.s1 t'.s1
  s2 : Doubles.Is p (H p) t.s2 t'.s2
  x : ∀ k, Doubles.Is p (H p) (t.x k) (t'.x k)
  xx : ∀ k, Doubles.Is p (H p) (t.xx k) (t'.xx k)

theorem threeForward_is {t : Table K} {t' : Table Int} (ht : t.Is p t') (h : Nat) {a : Nat → K} {a' : Nat → Int}
    (ha : ∀ j, Is p (H p + 4295000000) (a j) (a' j)) (j : Nat) :
    Is p (if j / h = 0 then 16 * p / 10 else 9 * p / 10) (threeForward (doubles rnd rint p) t h a j) (threeForward ints t' h a' j) := by
  have := hp.1; have := hp.2
  have u := ha (j % h)
  have v := ha (h + j % h)
  have r := ha (2 * h + j % h)
  have d := mulH R hp (subH R hp v r (by omega)) ht.c (by omega) (by omega)
  simp only [threeForward]
  split
  · exact (addH R hp (addH R hp u v (by omega)) r (by omega)).mono (by omega)
  · split
    · exact (mulH R hp (addH R hp (subH R hp u r (by omega)) d (by omega)) (ht.w _) (by omega) (by omega)).mono (by omega)
    · exact (mulH R hp (subH R hp (subH R hp u v (by omega)) d (by omega)) (ht.ww _) (by omega) (by omega)).mono (by omega)

theorem forwardAll_is {t : Table K} {t' : Table Int} (ht : t.Is p t') (m : Nat) (three : Bool) {a : Nat → K} {a' : Nat → Int}
    (ha : ∀ j, Is p (H p + 4295000000) (a j) (a' j)) (j : Nat) :
    Is p (F p) (forwardAll (doubles rnd rint p) t m three a j) (forwardAll ints t' m three a' j) := by
  have := hp.1; have := hp.2
  simp only [forwardAll]
  apply forward_is R hp ht.i ht.roots
  intro l
  cases three with
  | false => exact (ha _).mono (by simp; omega)
  | true =>
    simp only [ite_true, Bool.not_true, Bool.false_or]
    refine (threeForward_is R hp ht _ ha _).mono ?_
    have : (j / 2 ^ m * 2 ^ m + l) / 2 ^ m = j / 2 ^ m + l / 2 ^ m := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos m)]
    rw [this]
    by_cases c : j / 2 ^ m = 0
    · simp [c]; split <;> omega
    · simp [c]

theorem threeBackward_is {t : Table K} {t' : Table Int} (ht : t.Is p t') (h : Nat) {b : Nat → K} {b' : Nat → Int}
    (hb : ∀ j, Is p (8 * p) (b j) (b' j)) (j : Nat) :
    Is p (H p) (threeBackward (doubles rnd rint p) t h b j) (threeBackward ints t' h b' j) := by
  have := hp.1; have := hp.2
  have u := redH R hp (mulH R hp (hb (j % h)) ht.s (by omega) (by omega)) (by omega) (by omega)
  have v := mulH R hp (mulH R hp (hb (h + j % h)) (ht.x (j % h)) (by omega) (by omega)) ht.s1 (by omega) (by omega)
  have r := mulH R hp (mulH R hp (hb (2 * h + j % h)) (ht.xx (j % h)) (by omega) (by omega)) ht.s2 (by omega) (by omega)
  have d := mulH R hp (subH R hp v r (by omega)) ht.c (by omega) (by omega)
  simp only [threeBackward]
  split
  · exact redH R hp (addH R hp (addH R hp u v (by omega)) r (by omega)) (by omega) (by omega)
  · split
    · exact redH R hp (subH R hp (subH R hp u v (by omega)) d (by omega)) (by omega) (by omega)
    · exact redH R hp (addH R hp (subH R hp u r (by omega)) d (by omega)) (by omega) (by omega)

theorem backwardAll_is {t : Table K} {t' : Table Int} (ht : t.Is p t') (m : Nat) (three : Bool) {a : Nat → K} {a' : Nat → Int}
    (ha : ∀ j, Is p (2 * p) (a j) (a' j)) (j : Nat) :
    Is p (2 * p) (backwardAll (doubles rnd rint p) t m three a j) (backwardAll ints t' m three a' j) := by
  have := hp.1; have := hp.2
  have hb := fun j => backward_is R hp ht.i ht.inv m 0 true (fun l => ha (j / 2 ^ m * 2 ^ m + l)) (j % 2 ^ m)
  simp only [ite_true] at hb
  simp only [backwardAll]
  cases three with
  | true => exact (threeBackward_is R hp ht _ hb j).mono (by omega)
  | false => exact (mulH R hp (hb j) ht.s (by omega) (by omega)).mono (by omega)

/-- A limb is less than 2^64; its upper half may be more than 2^53, but it is 32 bits and zeros. -/
theorem split_is {high low : Nat → Int} (hh : ∀ j, 0 ≤ high j ∧ high j < 4294967296) (hl : ∀ j, 0 ≤ low j ∧ low j < 4294967296) (j : Nat) :
    Is p (H p + 4295000000) (split (doubles rnd rint p) (fun j => ((high j * 4294967296 : Int) : K)) (fun j => ((low j : Int) : K)) j)
      (split ints (fun j => high j * 4294967296) low j) := by
  have := hp.1; have := hp.2
  have := hh j; have := hl j
  have a : Is p 18446744073709551616 ((high j * 4294967296 : Int) : K) (high j * 4294967296) := ⟨_, 0, rfl, by omega, by omega, by omega⟩
  have b : Is p 4294967296 ((low j : Int) : K) (low j) := ⟨_, 0, rfl, by omega, by omega, by omega⟩
  exact addH R hp (reduce_is R hp a (by omega) (by omega) (N := (p + 10242) / 2) (by omega) (by omega)) b (by omega) |>.mono (by omega)

/-- **The transforms with doubles are exact: what they give are whole numbers, at most 2 p, that are modulo p what the same program
gives with whole numbers of any size, without rounding and reducing.** -/
theorem coefficients_is {t : Table K} {t' : Table Int} (ht : t.Is p t') (m : Nat) (three : Bool) {ah al bh bl : Nat → Int}
    (h1 : ∀ j, 0 ≤ ah j ∧ ah j < 4294967296) (h2 : ∀ j, 0 ≤ al j ∧ al j < 4294967296)
    (h3 : ∀ j, 0 ≤ bh j ∧ bh j < 4294967296) (h4 : ∀ j, 0 ≤ bl j ∧ bl j < 4294967296) (j : Nat) :
    Is p (2 * p)
      (coefficients (doubles rnd rint p) t m three (fun j => ((ah j * 4294967296 : Int) : K)) (fun j => ((al j : Int) : K))
        (fun j => ((bh j * 4294967296 : Int) : K)) (fun j => ((bl j : Int) : K)) j)
      (coefficients ints t' m three (fun j => ah j * 4294967296) al (fun j => bh j * 4294967296) bl j) := by
  have := hp.1; have := hp.2
  unfold coefficients
  apply backwardAll_is R hp ht m three
  intro j
  have x := forwardAll_is R hp ht m three (split_is R hp h1 h2) j
  have y := forwardAll_is R hp ht m three (split_is R hp h3 h4) j
  exact (mulH R hp x (redH R hp y (by omega) (by omega)) (by omega) (by omega)).mono (by omega)
end

/-! ### `join` -/

def P0 : Int := 1125896819834881
def P1 : Int := 1125894051594241
def P2 : Int := 1125893296619521

theorem prime0 : Prime50 P0 := by unfold Prime50 P0; omega
theorem prime1 : Prime50 P1 := by unfold Prime50 P1; omega
theorem prime2 : Prime50 P2 := by unfold Prime50 P2; omega

theorem dvd_of_mul {p i a z : Int} (h : p ∣ i * a - 1) (g : p ∣ a * z) : p ∣ z := by
  obtain ⟨k, hk⟩ := h; obtain ⟨l, hl⟩ := g
  exact ⟨i * l - k * z, by grind⟩

/-- A small number that is 0 modulo the three primes is 0. -/
theorem zero_of_primes {z : Int} (h0 : P0 ∣ z) (h1 : P1 ∣ z) (h2 : P2 ∣ z) (b1 : -(P0 * P1 * P2) < z) (b2 : z < P0 * P1 * P2) : z = 0 := by
  obtain ⟨a, rfl⟩ := h0
  obtain ⟨b, rfl⟩ := dvd_of_mul (i := 614124027735595) (by decide) h1
  rw [← Int.mul_assoc] at h2 b1 b2 ⊢
  obtain ⟨c, rfl⟩ := dvd_of_mul (i := 214932431815966) (by decide) h2
  simp only [P0, P1, P2] at *
  omega

/-- **The coefficient is u + p0 v + p0 p1 w, and w is not negative**, if u, v and w have the right remainders and are not too large. -/
theorem join_eq {c u v w : Int} (c0 : 0 ≤ c) (c1 : c < 178405961588244985132285746181186892047843328)
    (u0 : P0 ∣ u - c) (u1 : -(2 * P0) ≤ u) (u2 : u ≤ 2 * P0)
    (v0 : P1 ∣ u + P0 * v - c) (v1 : -((P1 + 9) / 2) ≤ v) (v2 : v ≤ (P1 + 9) / 2)
    (w0 : P2 ∣ u + P0 * v + P0 * P1 * w - c) (w1 : -((P2 + 9) / 2) ≤ w) (w2 : w ≤ (P2 + 9) / 2) :
    u + P0 * v + P0 * P1 * w = c ∧ 0 ≤ w := by
  have z : u + P0 * v + P0 * P1 * w - c = 0 := by
    apply zero_of_primes _ _ w0
    · clear u0 v0 w0; simp only [P0, P1, P2, Int.reduceMul, Int.reduceAdd, Int.reduceDiv, Int.reduceNeg] at *; omega
    · clear u0 v0 w0; simp only [P0, P1, P2, Int.reduceMul, Int.reduceAdd, Int.reduceDiv, Int.reduceNeg] at *; omega
    · have := Int.dvd_add u0 (Int.dvd_mul_right P0 (v + P1 * w))
      rwa [show u - c + P0 * (v + P1 * w) = u + P0 * v + P0 * P1 * w - c by rw [Int.mul_add, Int.mul_assoc]; omega] at this
    · have := Int.dvd_add v0 (Int.dvd_mul_right P1 (P0 * w))
      rwa [show u + P0 * v - c + P1 * (P0 * w) = u + P0 * v + P0 * P1 * w - c by rw [← Int.mul_assoc, Int.mul_comm P1 P0]; omega] at this
  refine ⟨by omega, ?_⟩
  clear w0 v0 u0
  simp only [P0, P1, P2, Int.reduceMul, Int.reduceAdd, Int.reduceDiv, Int.reduceNeg] at *
  omega

theorem second {p q i k c u v j : Int} (h : p * i - 1 = q * k) (hv : v = (c - u) * i + j * q) :
    u + p * v - c = q * ((c - u) * k + p * j) := by
  subst hv
  have : p * i = q * k + 1 := by omega
  grind

theorem third {p q r i i' k k' c u v w j : Int} (h : p * i - 1 = r * k) (h' : q * i' - 1 = r * k')
    (hw : w = ((c - u) * i - v) * i' + j * r) :
    u + p * v + p * q * w - c = r * ((c - u) * k + p * ((c - u) * i - v) * k' + p * q * j) := by
  subst hw
  have a : p * i = r * k + 1 := by omega
  have b : q * i' = r * k' + 1 := by omega
  have e : p * q * (((c - u) * i - v) * i' + j * r) = p * ((c - u) * i - v) * (q * i') + p * q * j * r := by grind
  rw [e, b]
  have f : p * ((c - u) * i - v) = (c - u) * (p * i) - p * v := by grind
  rw [f, a]
  grind

/-- What `join` computes for one coefficient from its three remainders: v and w; u is x0. -/
def digit1 (rnd : K → K) (rint : K → Int) (by01 x0 x1 : K) : K :=
  let o := doubles rnd rint P1
  o.red (o.mul (o.sub x1 x0) by01)
def digit2 (rnd : K → K) (rint : K → Int) (by02 by12 x0 v x2 : K) : K :=
  let o := doubles rnd rint P2
  o.red (o.mul (o.sub (o.mul (o.sub x2 x0) by02) v) by12)

theorem digits_right (R : Rounds e rnd rint) {by01 by02 by12 x0 x1 x2 : K} {i01 i02 i12 c : Int}
    (h01 : Is P1 ((P1 + 9) / 2) by01 i01) (h02 : Is P2 ((P2 + 9) / 2) by02 i02) (h12 : Is P2 ((P2 + 9) / 2) by12 i12)
    (g01 : P1 ∣ P0 * i01 - 1) (g02 : P2 ∣ P0 * i02 - 1) (g12 : P2 ∣ P1 * i12 - 1)
    (c0 : 0 ≤ c) (c1 : c < 178405961588244985132285746181186892047843328)
    (h0 : Is P0 (2 * P0) x0 c) (h1 : Is P1 (2 * P1) x1 c) (h2 : Is P2 (2 * P2) x2 c) :
    ∃ u v w : Int, x0 = (u : K) ∧ digit1 rnd rint by01 x0 x1 = (v : K) ∧
      digit2 rnd rint by02 by12 x0 (digit1 rnd rint by01 x0 x1) x2 = (w : K) ∧
      -(2 * P0) ≤ u ∧ u ≤ 2 * P0 ∧ -((P1 + 9) / 2) ≤ v ∧ v ≤ (P1 + 9) / 2 ∧ 0 ≤ w ∧ w ≤ (P2 + 9) / 2 ∧
      u + P0 * v + P0 * P1 * w = c := by
  have p1 := prime1; have p2 := prime2
  obtain ⟨u, ju, rfl, hu, u1, u2⟩ := h0
  have d1 : Is P1 ((P1 + 9) / 2) (digit1 rnd rint by01 (u : K) x1) ((c - u) * i01) := by
    have a := subH R p1 h1 (show Is P1 (2 * P0) (u : K) u from ⟨u, 0, rfl, by omega, u1, u2⟩) (by decide)
    exact redH R p1 (mulH R p1 a h01 (by decide) (by decide)) (by decide) (by decide)
  generalize digit1 rnd rint by01 (u : K) x1 = V at d1 ⊢
  obtain ⟨v, jv, rfl, hv, v1, v2⟩ := d1
  have d2 : Is P2 ((P2 + 9) / 2) (digit2 rnd rint by02 by12 (u : K) (v : K) x2) (((c - u) * i02 - v) * i12) := by
    have a := subH R p2 h2 (show Is P2 (2 * P0) (u : K) u from ⟨u, 0, rfl, by omega, u1, u2⟩) (by decide)
    have b := mulH R p2 a h02 (by decide) (by decide)
    have d := subH R p2 b (show Is P2 ((P1 + 9) / 2) (v : K) v from ⟨v, 0, rfl, by omega, v1, v2⟩) (by decide)
    exact redH R p2 (mulH R p2 d h12 (by decide) (by decide)) (by decide) (by decide)
  generalize digit2 rnd rint by02 by12 (u : K) (v : K) x2 = W at d2 ⊢
  obtain ⟨w, jw, rfl, hw, w1, w2⟩ := d2
  obtain ⟨k01, k01'⟩ := g01
  obtain ⟨k02, k02'⟩ := g02
  obtain ⟨k12, k12'⟩ := g12
  have r := join_eq (c := c) (u := u) (v := v) (w := w) c0 c1 ⟨ju, by rw [hu, Int.mul_comm]; omega⟩ u1 u2
    ⟨_, second k01' hv⟩ v1 v2 ⟨_, third k02' k12' hw⟩ w1 w2
  exact ⟨u, v, w, rfl, rfl, rfl, u1, u2, v1, v2, r.2, w2, r.1⟩
end

/-- The sum of `join` with words: s, m and h are the numbers of these names there. It gives the limb and the next carry. -/
def carry (s m h c0 c1 : Int) : Int × Int × Int :=
  let B := 18446744073709551616
  let a := m % B + s % B + c0
  let b := m / B % B + h % B + s / B % B + c1 + a / B
  (a % B, b % B, (h / B % B + (if s < 0 then B - 1 else 0) + b / B) % B)

/-- What is to hold of one step: the limb and the next carry are words, the carry is small, and nothing is lost. -/
def Carried (c c0 c1 : Int) (r : Int × Int × Int) : Prop :=
  r.1 + 18446744073709551616 * (r.2.1 + 18446744073709551616 * r.2.2) = c + c0 + 18446744073709551616 * c1 ∧
  0 ≤ r.1 ∧ r.1 < 18446744073709551616 ∧ 0 ≤ r.2.1 ∧ r.2.1 < 18446744073709551616 ∧ 0 ≤ r.2.2 ∧ r.2.2 < 1099511627776

theorem carry_right {c s m h c0 c1 : Int} (total : s + m + 18446744073709551616 * h = c) (hc0 : 0 ≤ c)
    (hc1 : c < 178405961588244985132285746181186892047843328)
    (s1 : -1267650600228229401496703205376 ≤ s) (s2 : s ≤ 1267650600228229401496703205376)
    (m1 : 0 ≤ m) (m2 : m < 20769187434139310514121985316880384) (h1 : 0 ≤ h) (h2 : h < 38685626227668133590597632)
    (a1 : 0 ≤ c0) (a2 : c0 < 18446744073709551616) (b1 : 0 ≤ c1) (b2 : c1 < 1099511627776) :
    Carried c c0 c1 (carry s m h c0 c1) := by
  simp only [Carried, carry, Int.reduceSub]
  rw [show m / 18446744073709551616 % 18446744073709551616 = m / 18446744073709551616 by omega,
    show h / 18446744073709551616 % 18446744073709551616 = h / 18446744073709551616 by omega]
  generalize hx : (if s < 0 then (18446744073709551615 : Int) else 0) = x
  obtain ⟨y, s3, y1⟩ : ∃ y, s / 18446744073709551616 % 18446744073709551616 = s / 18446744073709551616 + 18446744073709551616 * y ∧
      (y = 1 ∧ x = 18446744073709551615 ∧ s < 0 ∨ y = 0 ∧ x = 0 ∧ 0 ≤ s) := by
    by_cases g : s < 0
    · exact ⟨1, by omega, Or.inl ⟨rfl, by rw [← hx]; simp [g], g⟩⟩
    · exact ⟨0, by omega, Or.inr ⟨rfl, by rw [← hx]; simp [g], by omega⟩⟩
  rw [s3]
  clear hx s3
  generalize ha : m % 18446744073709551616 + s % 18446744073709551616 + c0 = a
  generalize hb : m / 18446744073709551616 + h % 18446744073709551616 + (s / 18446744073709551616 + 18446744073709551616 * y) + c1 + a / 18446744073709551616 = b
  generalize hd : h / 18446744073709551616 + x + b / 18446744073709551616 = d
  have whole : a % 18446744073709551616 + 18446744073709551616 * (b % 18446744073709551616 + 18446744073709551616 * (d - 18446744073709551616 * y)) =
      c + c0 + 18446744073709551616 * c1 := by omega
  clear ha hb hd
  have small : d % 18446744073709551616 = d - 18446744073709551616 * y := by omega
  rw [small]
  refine ⟨whole, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- One coefficient, u + p0 v + p0 p1 w, added to the carry c0 and c1. -/
def carryStep (u v w c0 c1 : Int) : Int × Int × Int :=
  carry (v * P0 + u) (w * (P0 * P1 % 18446744073709551616)) (w * (P0 * P1 / 18446744073709551616)) c0 c1

/-- u, v and w are as `digits_right` gives them for the coefficient c. -/
structure Digits (c u v w : Int) : Prop where
  c0 : 0 ≤ c
  c1 : c < 178405961588244985132285746181186892047843328
  u1 : -(2 * P0) ≤ u
  u2 : u ≤ 2 * P0
  v1 : -((P1 + 9) / 2) ≤ v
  v2 : v ≤ (P1 + 9) / 2
  w1 : 0 ≤ w
  w2 : w ≤ (P2 + 9) / 2
  eq : u + P0 * v + P0 * P1 * w = c

theorem carryStep_right {c u v w c0 c1 : Int} (d : Digits c u v w)
    (a1 : 0 ≤ c0) (a2 : c0 < 18446744073709551616) (b1 : 0 ≤ c1) (b2 : c1 < 1099511627776) :
    Carried c c0 c1 (carryStep u v w c0 c1) := by
  obtain ⟨hc0, hc1, u1, u2, v1, v2, w1, w2, eq⟩ := d
  unfold carryStep
  simp only [P0, P1, P2, Int.reduceMul, Int.reduceAdd, Int.reduceDiv, Int.reduceNeg, Int.reduceMod] at *
  apply carry_right <;> omega

/-- The limbs up to the n-th, as a number, and the carry behind them. -/
def joined (u v w : Nat → Int) : Nat → Int × Int × Int
  | 0 => (0, 0, 0)
  | n + 1 =>
    let r := joined u v w n
    let t := carryStep (u n) (v n) (w n) r.2.1 r.2.2
    (r.1 + t.1 * 18446744073709551616 ^ n, t.2.1, t.2.2)

/-- The polynomial at B = 2^64. -/
def value (c : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => value c n + c n * 18446744073709551616 ^ n

theorem joined_is {c u v w : Nat → Int} (d : ∀ i, Digits (c i) (u i) (v i) (w i)) (n : Nat) :
    let r := joined u v w n
    r.1 + 18446744073709551616 ^ n * (r.2.1 + 18446744073709551616 * r.2.2) = value c n ∧ 0 ≤ r.1 ∧ r.1 < 18446744073709551616 ^ n ∧
    0 ≤ r.2.1 ∧ r.2.1 < 18446744073709551616 ∧ 0 ≤ r.2.2 ∧ r.2.2 < 1099511627776 := by
  induction n with
  | zero => simp [joined, value]
  | succ n ih =>
    simp only at ih ⊢
    obtain ⟨e, r1, r2, a1, a2, b1, b2⟩ := ih
    obtain ⟨e', t1, t2, c1, c2, d1, d2⟩ := carryStep_right (d n) a1 a2 b1 b2
    simp only [joined, value]
    generalize joined u v w n = r at *
    generalize carryStep (u n) (v n) (w n) r.2.1 r.2.2 = t at *
    have P : (0 : Int) < 18446744073709551616 ^ n := Int.pow_pos (by decide)
    have s : (18446744073709551616 : Int) ^ (n + 1) = 18446744073709551616 ^ n * 18446744073709551616 := Int.pow_succ ..
    rw [s]
    generalize (18446744073709551616 : Int) ^ n = Q at *
    have x1 := Int.mul_nonneg t1 (show 0 ≤ Q by omega)
    have x2 := Int.mul_le_mul_of_nonneg_right (show t.1 ≤ 18446744073709551615 by omega) (show 0 ≤ Q by omega)
    refine ⟨?_, by omega, by omega, c1, c2, d1, d2⟩
    rw [← e]
    have : Q * (t.1 + 18446744073709551616 * (t.2.1 + 18446744073709551616 * t.2.2)) = Q * (c n + r.2.1 + 18446744073709551616 * r.2.2) := by rw [e']
    grind

/-- **The limbs are those of the product**, if there are enough of them for it. -/
theorem joined_right {c u v w : Nat → Int} (d : ∀ i, Digits (c i) (u i) (v i) (w i)) (n : Nat) (h : value c n < 18446744073709551616 ^ n) :
    joined u v w n = (value c n, 0, 0) := by
  obtain ⟨e, r1, r2, a1, a2, b1, b2⟩ := joined_is d n
  generalize joined u v w n = r at *
  obtain ⟨r, c0, c1⟩ := r
  simp only at *
  have P : (0 : Int) < 18446744073709551616 ^ n := Int.pow_pos (by decide)
  generalize (18446744073709551616 : Int) ^ n = Q at *
  have z : c0 + 18446744073709551616 * c1 = 0 := by
    apply Classical.byContradiction; intro g
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c0 + 18446744073709551616 * c1 by omega) (show 0 ≤ Q by omega)
    omega
  rw [z] at e
  rw [show c0 = 0 by omega, show c1 = 0 by omega, ← e]
  simp

/-- A coefficient is a sum of at most 2^19 products of two limbs: it is less than a seventh of p0 p1 p2. -/
def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum f n + f n
theorem coefficient_small {x y : Nat → Int} (hx : ∀ i, 0 ≤ x i ∧ x i < 18446744073709551616) (hy : ∀ i, 0 ≤ y i ∧ y i < 18446744073709551616)
    {n : Nat} (hn : n ≤ 524288) : 0 ≤ sum (fun i => x i * y i) n ∧ sum (fun i => x i * y i) n < 178405961588244985132285746181186892047843328 := by
  have : ∀ n : Nat, 0 ≤ sum (fun i => x i * y i) n ∧ sum (fun i => x i * y i) n ≤ (n : Int) * 340282366920938463426481119284349108225 := by
    intro n
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      have a := Int.mul_nonneg (hx n).1 (hy n).1
      have b := Int.mul_le_mul (show x n ≤ 18446744073709551615 by have := hx n; omega) (show y n ≤ 18446744073709551615 by have := hy n; omega) (hy n).1 (by decide)
      simp only [sum]
      omega
  have := this n
  omega

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
variable {e : K} {rnd : K → K} {rint : K → Int}

/-- The upper halves of the limbs, times 2^32, and the lower halves, as doubles and as whole numbers. -/
def upper (a : Nat → Int) (j : Nat) : Int := a j / 4294967296 * 4294967296
def lower (a : Nat → Int) (j : Nat) : Int := a j % 4294967296

/-- `product`, up to `join`, for one prime. -/
def modulo (rnd : K → K) (rint : K → Int) (p : Int) (t : Table K) (m : Nat) (three : Bool) (a b : Nat → Int) : Nat → K :=
  coefficients (doubles rnd rint p) t m three (fun j => ((upper a j : Int) : K)) (fun j => ((lower a j : Int) : K))
    (fun j => ((upper b j : Int) : K)) (fun j => ((lower b j : Int) : K))

/-- The same with whole numbers. -/
def exactly (t : Table Int) (m : Nat) (three : Bool) (a b : Nat → Int) : Nat → Int :=
  coefficients ints t m three (upper a) (lower a) (upper b) (lower b)

theorem modulo_is (R : Rounds e rnd rint) {p : Int} (hp : Prime50 p) {t : Table K} {t' : Table Int} (ht : t.Is p t') (m : Nat) (three : Bool)
    {a b : Nat → Int} (ha : ∀ j, 0 ≤ a j ∧ a j < 18446744073709551616) (hb : ∀ j, 0 ≤ b j ∧ b j < 18446744073709551616) (j : Nat) :
    Is p (2 * p) (modulo rnd rint p t m three a b j) (exactly t' m three a b j) :=
  coefficients_is R hp ht m three (ah := fun j => a j / 4294967296) (al := lower a) (bh := fun j => b j / 4294967296) (bl := lower b)
    (fun j => by have := ha j; omega) (fun j => by unfold lower; omega) (fun j => by have := hb j; omega) (fun j => by unfold lower; omega) j

/-- **The product with doubles is exact.** If the program with whole numbers gives the coefficients c of the product modulo the three
primes, and these are below 2^147, then the words that `join` makes of the doubles are the limbs of the product: there is no error of
rounding, and no number is too large on the way. -/
theorem product_right (R : Rounds e rnd rint) {t0 t1 t2 : Table K} {t0' t1' t2' : Table Int}
    (h0 : t0.Is P0 t0') (h1 : t1.Is P1 t1') (h2 : t2.Is P2 t2') (m : Nat) (three : Bool)
    {a b c : Nat → Int} (ha : ∀ j, 0 ≤ a j ∧ a j < 18446744073709551616) (hb : ∀ j, 0 ≤ b j ∧ b j < 18446744073709551616)
    (hc : ∀ j, 0 ≤ c j ∧ c j < 178405961588244985132285746181186892047843328)
    (c0 : ∀ j, P0 ∣ exactly t0' m three a b j - c j) (c1 : ∀ j, P1 ∣ exactly t1' m three a b j - c j)
    (c2 : ∀ j, P2 ∣ exactly t2' m three a b j - c j)
    {by01 by02 by12 : K} {i01 i02 i12 : Int}
    (h01 : Is P1 ((P1 + 9) / 2) by01 i01) (h02 : Is P2 ((P2 + 9) / 2) by02 i02) (h12 : Is P2 ((P2 + 9) / 2) by12 i12)
    (g01 : P1 ∣ P0 * i01 - 1) (g02 : P2 ∣ P0 * i02 - 1) (g12 : P2 ∣ P1 * i12 - 1)
    (n : Nat) (hn : value c n < 18446744073709551616 ^ n) :
    ∃ u v w : Nat → Int,
      (∀ j, modulo rnd rint P0 t0 m three a b j = ((u j : Int) : K)) ∧
      (∀ j, digit1 rnd rint by01 (u j : K) (modulo rnd rint P1 t1 m three a b j) = ((v j : Int) : K)) ∧
      (∀ j, digit2 rnd rint by02 by12 (u j : K) (v j : K) (modulo rnd rint P2 t2 m three a b j) = ((w j : Int) : K)) ∧
      joined u v w n = (value c n, 0, 0) := by
  have change : ∀ {p M z z' : Int} {x : K}, Is p M x z → p ∣ z - z' → Is p M x z' := by
    intro p M z z' x h g
    obtain ⟨r, j, e, f, a, b⟩ := h
    obtain ⟨k, hk⟩ := g
    exact ⟨r, j + k, e, by rw [Int.add_mul, Int.mul_comm k p]; omega, a, b⟩
  have all := fun j => digits_right R h01 h02 h12 g01 g02 g12 (hc j).1 (hc j).2
    (change (modulo_is R prime0 h0 m three ha hb j) (c0 j)) (change (modulo_is R prime1 h1 m three ha hb j) (c1 j))
    (change (modulo_is R prime2 h2 m three ha hb j) (c2 j))
  obtain ⟨u, all⟩ := Classical.axiomOfChoice all
  obtain ⟨v, all⟩ := Classical.axiomOfChoice all
  obtain ⟨w, all⟩ := Classical.axiomOfChoice all
  refine ⟨u, v, w, fun j => (all j).1, fun j => ?_, fun j => ?_, joined_right (fun j => ?_) n hn⟩
  all_goals obtain ⟨hu, hv, hw, u1, u2, v1, v2, w1, w2, eq⟩ := all j
  · rw [← hu]; exact hv
  · rw [← hu, ← hv]; exact hw
  · exact ⟨(hc j).1, (hc j).2, u1, u2, v1, v2, w1, w2, eq⟩
end
end Edoxa.Doubles
