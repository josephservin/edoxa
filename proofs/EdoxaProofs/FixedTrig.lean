/-
`sin` and `cos` of `precise` for up to 4,500 bits (edoxac/runtime/fixed.h), and `sin` and `cos` for all.

The steps are those of QuickTrig256.lean with W = 64 n bits behind the point: x = k pi/2 +- t, t = i/32 + j/1024 + l/32768 + u with u < 2^-15. The two series
run through the loop of Fixed.lean with changing signs: sin u / u in v = u^2, and d = sin (u/2) / (u/2) in v/4, which has the same powers and four times the
factors; 1 - cos u = v d^2 / 2.

* `trigUp_near`, `half_near`   the tables
* `rest_moves`     the series changes by at most three times as much as its argument
* `series_sinc`    the loop gives sin y / y, wrong by at most 26 units
* `trigPartF_near`, `trigF_near`   sin t and cos t; sin x and cos x for the middle of a ball
* `sinCos_sound`, `sin_sound`, `cos_sound`   **if x is in the ball a, and `sin` (`cos`) of a gives a ball, then sin x (cos x) is in it**
-/
import EdoxaProofs.Fixed
import EdoxaProofs.FixedTrigTables
import EdoxaProofs.QuickTrig256
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 6000

/-! ### The model -/

/-- The factors of sin y / y as a series in g y^2 -/
def sincFactor (g k : Nat) : Nat := g * sinTerm k

/-- Sine and cosine of a + b, half as large as the product of the sizes of the two pairs -/
def turnF (W : Nat) (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.2 / 2 ^ W + a.2 * b.1 / 2 ^ W, a.2 * b.2 / 2 ^ W - a.1 * b.1 / 2 ^ W)

/-- sin u, for u = U / 2^(64 n) -/
def sinF (n m U : Nat) : Nat :=
  (sumLoop (sincFactor 1) (-1) n 30 m (U * U / 2 ^ (64 * n)) (terms (sincFactor 1) 30 (64 * n : Nat) 1 0 - 1) 0 1).toNat * U / 2 ^ (64 * n)
/-- 1 - cos u -/
def versineF (n m U : Nat) : Nat :=
  let v := U * U / 2 ^ (64 * n)
  let d := (sumLoop (sincFactor 4) (-1) n 30 m v (terms (sincFactor 4) 30 (64 * n : Nat) 1 0 - 1) 0 1).toNat
  d * (d * v / 2 ^ (64 * n)) / 2 ^ (64 * n) / 2

/-- Sine and cosine of the number in the tables, 2^(64 n - 3) times -/
def tablesF (n T : Nat) : Nat × Nat :=
  let W := 64 * n
  let cut := fun A : Nat => A / 2 ^ (4608 - W)
  let i := T / 2 ^ (W - 5)
  let j := T / 2 ^ (W - 10) % 32
  let l := T / 2 ^ (W - 15) % 32
  turnF W (turnF W (cut (fixedSin32.getD i 0), cut (fixedCos32.getD i 0)) (cut (fixedSin1024.getD j 0), cut (fixedCos1024.getD j 0)))
    (cut (fixedSin32768.getD l 0), cut (fixedCos32768.getD l 0))

/-- sin t and cos t for t = T / 2^(64 n), 2^(64 n - 3) times -/
def trigPartF (n T : Nat) : Nat × Nat :=
  let W := 64 * n
  let U := T % 2 ^ (W - 15)
  let m := groups (2 * terms (sincFactor 1) 30 W 1 0)
  let a := sinF n m U
  let b := versineF n m U
  let p := tablesF n T
  (p.1 - p.1 * b / 2 ^ W + p.2 * a / 2 ^ W, p.2 - p.2 * b / 2 ^ W - p.1 * a / 2 ^ W)

/-- The number k of quarter turns next to V / 2^(64 n), whether they are too many, and the rest. -/
def quartersF (n V : Nat) : Nat × Bool × Nat :=
  let k := (V / 2 ^ (64 * n - 40) * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104
  let H := 2 * k * (quarterFixed / 2 ^ (4608 - 64 * n)) / 2 ^ 64
  if H ≤ V then (k, false, V - H) else (k, true, H - V)

/-- Sine and cosine of the middle of the ball, if it is for this. A small angle takes more limbs. -/
def trigF (x : Ball) (p : Int) : Option (Ball × Ball) :=
  let n := limbsFor (p + Max.max 0 (-(len x.m.natAbs + x.e)))
  if 4 ≤ p ∧ p ≤ 4500 ∧ x.m ≠ 0 ∧ -2 ^ 40 ≤ x.e ∧ len x.m.natAbs + x.e ≤ 20 ∧ n ≤ 72 then
    let q := quartersF n (shift x.m.natAbs (x.e + (64 * n : Nat)))
    if q.2.2 < 26 * 2 ^ (64 * n - 5) then
      let t := trigPartF n q.2.2
      let r := turned q.1 (if q.2.1 then -(t.1 : Int) else t.1) t.2
      some ({ m := if x.m < 0 then -r.1 else r.1, r := 64, e := 3 - (64 * n : Nat) }, { m := r.2, r := 64, e := 3 - (64 * n : Nat) })
    else none
  else none

/-- With 128 bits, or else with 256, or else with as many as it takes. -/
def anyTrig (x : Ball) (p : Int) : Option (Ball × Ball) := match quickTrig x p with
  | some z => some z
  | none => match trig256 x p with
    | some z => some z
    | none => trigF x p

/-- `sin_cos`. -/
def sinCos (x : Ball) (p : Int) : Result (Ball × Ball) :=
  match anyTrig x p with
  | some z => if 0 < len x.r + x.e then .error .tooFew else do
    let s ← round z.1 (p + 8)
    let c ← round z.2 (p + 8)
    trigRest x (s, c) p
  | none => sinCosLong x p

def sin (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).1 (lit 0) p
def cos (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).2 (lit 0) p

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {sn cs : K → K}

/-! ### The tables -/

theorem inBandF_sound {v : K} {c : Ball} (hv : Holds v c) {a b : Int} {s : Nat} (t : inBandF c a b s = true) :
    (a : K) ≤ v * 2 ^ s ∧ v * 2 ^ s ≤ (b : K) := by
  unfold inBandF at t
  have t := _root_.of_decide_eq_true t
  obtain ⟨t0, t1, t2, t3⟩ := t
  unfold Holds at hv
  obtain ⟨n, hn⟩ : ∃ n : Nat, c.e = n - (5000 : Nat) := ⟨(c.e + 5000).toNat, by omega⟩
  rw [show (c.e + 5000).toNat = n by omega] at t1 t2
  have t1 := le_cast (K := K) t1
  have t2 := le_cast (K := K) t2
  rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, cast_pow] at t1 t2
  have pw : (2 : K) ^ c.e * 2 ^ (5000 : Nat) = 2 ^ n := by
    rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, hn, ← Field.zpow_natCast]; congr 1; omega
  have p5000 := Std.le_of_lt (pow_pos (K := K) 5000)
  have v1 := OrderedRing.mul_le_mul_of_nonneg_right hv.1 p5000
  have v2 := OrderedRing.mul_le_mul_of_nonneg_right hv.2 p5000
  rw [Semiring.mul_assoc, pw] at v1 v2
  have sp : (2 : K) ^ 5000 = 2 ^ s * 2 ^ (5000 - s) := by rw [← Semiring.pow_add]; congr 1; omega
  rw [sp, ← Semiring.mul_assoc] at v1 v2
  constructor <;> apply le_of_mul (pow_pos (K := K) (5000 - s))
  · exact Std.le_trans t1 v1
  · exact Std.le_trans v2 t2

theorem bothF_sound (t : IsTrig sn cs) {m k p : Int} (hp : 0 < p) {a1 b1 a2 b2 : Int} {s : Nat}
    (r : bothInF (sinCosLong { m := m, r := 0, e := k } p) a1 b1 a2 b2 s = true) :
    ((a1 : K) ≤ sn ((m : K) * 2 ^ k) * 2 ^ s ∧ sn ((m : K) * 2 ^ k) * 2 ^ s ≤ (b1 : K)) ∧
    ((a2 : K) ≤ cs ((m : K) * 2 ^ k) * 2 ^ s ∧ cs ((m : K) * 2 ^ k) * 2 ^ s ≤ (b2 : K)) := by
  unfold bothInF at r
  split at r
  · next c hc =>
    have v := sinCosLong_sound t hp point hc
    rw [Bool.and_eq_true] at r
    exact ⟨inBandF_sound v.1 r.1, inBandF_sound v.2 r.2⟩
  · cases r

/-- P is y 2^4900, wrong by at most E -/
def Beside (P : Int) (E : Nat) (y : K) : Prop := Near (P : K) (y * 2 ^ 4900) ((E : Int) : K)

/-- One floor of two products -/
theorem beside_step {B P Q S C q s c s1 c1 e f : K} (B1 : 1 ≤ B) (f1 : 1 ≤ f) (nP : Near P (s * B) e) (nQ : Near Q (c * B) e)
    (nS : Near S (s1 * B) f) (nC : Near C (c1 * B) f) (S0 : -B ≤ S) (S1 : S ≤ B) (C0 : -B ≤ C) (C1 : C ≤ B)
    (us : -1 ≤ s ∧ s ≤ 1) (uc : -1 ≤ c ∧ c ≤ 1) (q1 : q * B ≤ P * C + Q * S) (q2 : P * C + Q * S ≤ q * B + B) :
    Near q ((s * c1 + c * s1) * B) (2 * e + 3 * f) := by
  have a := mul_bound nP.1 nP.2 C0 C1
  have b := mul_bound nQ.1 nQ.2 S0 S1
  have g := mul_bound us.1 us.2 nC.1 nC.2
  have d := mul_bound uc.1 uc.2 nS.1 nS.2
  have B0 : 0 ≤ B := by grind
  have p : 0 < B := by grind
  have g1 := OrderedRing.mul_le_mul_of_nonneg_right g.1 B0
  have g2 := OrderedRing.mul_le_mul_of_nonneg_right g.2 B0
  have d1 := OrderedRing.mul_le_mul_of_nonneg_right d.1 B0
  have d2 := OrderedRing.mul_le_mul_of_nonneg_right d.2 B0
  have f2 := OrderedRing.mul_le_mul_of_nonneg_right f1 B0
  clear nP nQ nS nC S0 S1 C0 C1 us uc g d
  unfold Near
  constructor <;> apply le_of_mul p <;> grind

theorem trigUp_near (t : IsTrig sn cs) {S C : Int} {E : Nat} (hE : 1 ≤ E) {θ : K} (nS : Beside S E (sn θ)) (nC : Beside C E (cs θ))
    (b : stepIn (S, C) = true) (i : Nat) :
    Beside (trigUp S C i).1 (5 ^ i * E) (sn (((i : Int) : K) * θ)) ∧ Beside (trigUp S C i).2 (5 ^ i * E) (cs (((i : Int) : K) * θ)) := by
  have b := _root_.of_decide_eq_true b
  dsimp only at b
  have two : ((2 ^ 4900 : Int) : K) = 2 ^ 4900 := cast_pow 4900
  have B1 : (1 : K) ≤ 2 ^ 4900 := by
    have := le_cast (K := K) (show (1 : Int) ≤ (2 ^ 4900 : Nat) by have := Nat.two_pow_pos 4900; omega)
    rwa [Ring.intCast_one, cast_nat_pow] at this
  have b0 := le_cast (K := K) b.1
  have b1 := le_cast (K := K) b.2.1
  have b2 := le_cast (K := K) b.2.2.1
  have b3 := le_cast (K := K) b.2.2.2
  rw [two] at b1 b3
  rw [Ring.intCast_zero] at b0 b2
  have E1 := le_cast (K := K) (show (1 : Int) ≤ E by omega)
  rw [Ring.intCast_one] at E1
  induction i with
  | zero =>
    unfold trigUp Beside
    rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show (0 : K) * θ = 0 by grind, sin_zero t, t.one, Nat.pow_zero, Nat.one_mul, two, Ring.intCast_zero]
    unfold Near
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  | succ i ih =>
    obtain ⟨i1, i2⟩ := ih
    have ang : (((i + 1 : Nat) : Int) : K) * θ = ((i : Int) : K) * θ + θ := by
      rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one]; grind
    rw [ang, t.addS, t.addC]
    have un := trig_unit t (((i : Int) : K) * θ)
    have grow : (((5 ^ i * E : Nat) : Int) : K) * 2 + 3 * ((E : Int) : K) ≤ (((5 ^ (i + 1) * E : Nat) : Int) : K) := by
      have := Nat.mul_le_mul_right E (Nat.one_le_pow i 5 (by decide))
      have := le_cast (K := K) (show ((5 ^ i * E : Nat) : Int) * 2 + 3 * (E : Int) ≤ ((5 ^ (i + 1) * E : Nat) : Int) by
        rw [Nat.pow_succ, show 5 ^ i * 5 * E = 5 ^ i * E * 5 by rw [Nat.mul_right_comm]]; omega)
      rwa [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2, show ((3 : Int) : K) = 3 from Ring.intCast_ofNat 3] at this
    unfold Beside at *
    have fl : ∀ X : Int, ((X / 2 ^ 4900 : Int) : K) * 2 ^ 4900 ≤ (X : K) ∧ (X : K) ≤ ((X / 2 ^ 4900 : Int) : K) * 2 ^ 4900 + 2 ^ 4900 := by
      intro X
      have p : (0 : Int) < 2 ^ 4900 := by exact_mod_cast Nat.two_pow_pos 4900
      have a := le_cast (K := K) (Int.ediv_mul_le X (Int.ne_of_gt p))
      have c := le_cast (K := K) (Int.le_of_lt (Int.lt_ediv_add_one_mul_self X p))
      rw [Ring.intCast_mul, two] at a
      rw [Ring.intCast_mul, Ring.intCast_add, two, Ring.intCast_one] at c
      constructor <;> grind
    have e1 := fl ((trigUp S C i).1 * C + (trigUp S C i).2 * S)
    have e2 := fl ((trigUp S C i).2 * C - (trigUp S C i).1 * S)
    rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul] at e1
    rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul] at e2
    unfold trigUp
    dsimp only
    generalize (((trigUp S C i).1 * C + (trigUp S C i).2 * S) / 2 ^ 4900 : Int) = q1 at *
    generalize (((trigUp S C i).2 * C - (trigUp S C i).1 * S) / 2 ^ 4900 : Int) = q2 at *
    generalize ((trigUp S C i).1 : K) = P at *
    generalize ((trigUp S C i).2 : K) = Q at *
    generalize (((5 ^ i * E : Nat) : Int) : K) = e at *
    generalize (((5 ^ (i + 1) * E : Nat) : Int) : K) = e' at *
    generalize ((E : Int) : K) = f at *
    generalize (S : K) = S' at *
    generalize (C : K) = C' at *
    generalize (2 : K) ^ 4900 = B at *
    generalize sn (((i : Int) : K) * θ) = s at *
    generalize cs (((i : Int) : K) * θ) = c at *
    have r1 := beside_step B1 E1 i1 i2 nS nC (by grind) b1 (by grind) b3 un.1 un.2 e1.1 e1.2
    have r2 := beside_step (S := -S') (s1 := -sn θ) B1 E1 i2 i1 (by unfold Near at *; constructor <;> grind) nC (by grind) (by grind) (by grind) b3 un.2 un.1
      (q := (q2 : K)) (by grind) (by grind)
    clear fl nS nC i1 i2 e1 e2 un b0 b1 b2 b3 ang two
    unfold Near at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem more_beside {P : Int} {E F : Nat} {y : K} (h : Beside P E y) (l : E ≤ F) : Beside P F y := by
  have := le_cast (K := K) (show (E : Int) ≤ F by omega)
  unfold Beside Near at *
  constructor <;> grind

/-- 1/32768, 1/1024 and 1/32 -/
theorem trigSteps_near (t : IsTrig sn cs) :
    (Beside sinFirst 1 (sn (2 ^ (-(15 : Nat) : Int))) ∧ Beside cosFirst 1 (cs (2 ^ (-(15 : Nat) : Int)))) ∧
    (Beside trigStep10.1 (5 ^ 32) (sn (2 ^ (-(10 : Nat) : Int))) ∧ Beside trigStep10.2 (5 ^ 32) (cs (2 ^ (-(10 : Nat) : Int)))) ∧
    (Beside trigStep5.1 (5 ^ 64) (sn (2 ^ (-(5 : Nat) : Int))) ∧ Beside trigStep5.2 (5 ^ 64) (cs (2 ^ (-(5 : Nat) : Int)))) := by
  have w := bothF_sound t (by omega) trigStepRight
  rw [Ring.intCast_one, show (1 : K) * 2 ^ (-15 : Int) = 2 ^ (-(15 : Nat) : Int) by rw [show (-15 : Int) = -(15 : Nat) by rfl]; grind, Ring.intCast_add, Ring.intCast_add, Ring.intCast_one] at w
  have a : Beside sinFirst 1 (sn (2 ^ (-(15 : Nat) : Int))) ∧ Beside cosFirst 1 (cs (2 ^ (-(15 : Nat) : Int))) := by
    unfold Beside Near
    rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  have up : ∀ b : Nat, (((32 : Nat) : Int) : K) * 2 ^ (-(b : Int)) = 2 ^ (5 - (b : Int)) := by
    intro b
    rw [show (((32 : Nat) : Int) : K) = 32 from Ring.intCast_ofNat 32, show 5 - (b : Int) = 5 + -(b : Int) by omega, Field.zpow_add two_ne,
      show ((2 : K) ^ (5 : Int)) = 2 ^ (5 : Nat) from Field.zpow_natCast 2 5]
    grind
  have b := trigUp_near t (by decide) a.1 a.2 stepsIn.1 32
  rw [up 15] at b
  have b : Beside trigStep10.1 (5 ^ 32) (sn (2 ^ (-(10 : Nat) : Int))) ∧ Beside trigStep10.2 (5 ^ 32) (cs (2 ^ (-(10 : Nat) : Int))) := b
  have c := trigUp_near t (by decide) b.1 b.2 stepsIn.2.1 32
  rw [up 10] at c
  exact ⟨a, b, more_beside c.1 (by decide), more_beside c.2 (by decide)⟩

/-- A number of a table with W bits is y / 2, but for little more than a unit. -/
theorem half_near {W : Nat} (l : W ≤ 4608) {h : K} (u : Unit W h) {P : Int} {E A : Nat} {y : K} (hE : E ≤ 2 ^ 224) (b : Beside P E y) (c : halfOf P (2 ^ 224) A = true) :
    Near (val h (A / 2 ^ (4608 - W))) (y / 2) (33 / 32 * h) := by
  have c := _root_.of_decide_eq_true c
  have b := more_beside b hE
  unfold Beside at b
  have hp := Nat.two_pow_pos (4608 - W)
  have q1 := Nat.div_mul_le_self A (2 ^ (4608 - W))
  have q2 : A + 1 ≤ (A / 2 ^ (4608 - W) + 1) * 2 ^ (4608 - W) := by
    have := Nat.lt_div_mul_add (a := A) hp
    rw [Nat.add_mul]; omega
  generalize A / 2 ^ (4608 - W) = D at *
  have q1 := le_cast (K := K) (show ((D * 2 ^ (4608 - W) : Nat) : Int) ≤ (A : Int) by exact_mod_cast q1)
  have q2 := le_cast (K := K) (show ((A : Int) + 1) ≤ (((D + 1) * 2 ^ (4608 - W) : Nat) : Int) by exact_mod_cast q2)
  have c1 := le_cast (K := K) c.1
  have c2 := le_cast (K := K) c.2
  rw [Int.natCast_mul, Ring.intCast_mul, cast_nat_pow] at q1
  rw [Int.natCast_mul, Ring.intCast_mul, cast_nat_pow, Int.natCast_add, Ring.intCast_add, Ring.intCast_add, show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one, Ring.intCast_one] at q2
  rw [Ring.intCast_mul, Ring.intCast_add, cast_nat_pow, cast_pow] at c1
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_add, cast_nat_pow, cast_pow, Ring.intCast_one] at c2
  rw [cast_nat_pow] at b
  have pw : (2 : K) ^ 4900 * h = 2 ^ (4608 - W) * 2 ^ 293 * (1 / 2) := by
    have o := u.one
    have e1 : (2 : K) ^ 4900 = 2 ^ (4608 - W) * 2 ^ 292 * 2 ^ W := by rw [← Semiring.pow_add, ← Semiring.pow_add]; congr 1; omega
    have e2 : (2 : K) ^ 293 = 2 ^ 292 * 2 := by rw [← Semiring.pow_succ]
    rw [e1, e2]; grind
  have G1 : (1 : K) ≤ 2 ^ (4608 - W) := by
    have := le_cast (K := K) (show (1 : Int) ≤ (2 ^ (4608 - W) : Nat) by omega)
    rwa [Ring.intCast_one, cast_nat_pow] at this
  have t224 : (2 : K) ^ 293 = 2 ^ 224 * 590295810358705651712 := by
    rw [show (293 : Nat) = 224 + 69 by rfl, Semiring.pow_add]
    congr 1
    grind
  have p224 := pow_pos (K := K) 224
  have p := OrderedRing.mul_pos (show (0 : K) < 2 ^ (4608 - W) by grind) (pow_pos (K := K) 293)
  have p293 := Std.le_of_lt (pow_pos (K := K) 293)
  have h0 := u.pos
  unfold val
  generalize ((D : Int) : K) = δ at *
  generalize ((A : Int) : K) = α at *
  generalize (P : K) = π at *
  -- the two errors of 2^224 count for less than 1/32
  have m1 := OrderedRing.mul_le_mul_of_nonneg_right q1 p293
  have m2 := OrderedRing.mul_le_mul_of_nonneg_right q2 p293
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right G1 p293
  unfold Near at b
  have l1 : δ * (2 ^ (4608 - W) * 2 ^ 293) - 1 / 32 * (2 ^ (4608 - W) * 2 ^ 293) ≤ y * 2 ^ 4900 := by grind
  have l2 : y * 2 ^ 4900 ≤ (δ + 1) * (2 ^ (4608 - W) * 2 ^ 293) + 1 / 32 * (2 ^ (4608 - W) * 2 ^ 293) := by grind
  have l1 := OrderedRing.mul_le_mul_of_nonneg_right l1 (Std.le_of_lt h0)
  have l2 := OrderedRing.mul_le_mul_of_nonneg_right l2 (Std.le_of_lt h0)
  rw [Semiring.mul_assoc y, pw] at l1 l2
  generalize (2 : K) ^ (4608 - W) * 2 ^ 293 = G at *
  clear m1 m2 m3 q1 q2 c1 c2 b t224 p224 G1 p293 pw
  unfold Near
  constructor <;> apply le_of_mul p <;> grind

/-! ### Products -/

theorem more_near {a b e f : K} (n : Near a b e) (l : e ≤ f) : Near a b f := by unfold Near at *; constructor <;> grind

/-- A product, cut off -/
theorem times_near {W A B : Nat} {h x y ex ey a b : K} (u : Unit W h) (nA : Near (val h A) x (ex * h)) (nB : Near (val h B) y (ey * h))
    (x1 : -a ≤ x) (x2 : x ≤ a) (B1 : val h B ≤ b) : Near (val h (A * B / 2 ^ W)) (x * y) ((ex * b + a * ey + 1) * h) := by
  have n := productF_near u (A := A) (B := B)
  have B0 := val_nonneg u B
  have h0 := u.pos
  have p := mul_bound nA.1 nA.2 (show -b ≤ val h B by grind) B1
  have q := mul_bound x1 x2 nB.1 nB.2
  unfold Near
  constructor <;> grind

theorem nat_near {a : Int} {h y e : K} (h0 : 0 < h) (y0 : 0 ≤ y) (n : Near ((a : K) * h) y e) : Near (val h a.toNat) y e := by
  unfold val
  by_cases c : 0 ≤ a
  · rwa [Int.toNat_of_nonneg c]
  · rw [show ((a.toNat : Nat) : Int) = 0 by omega, Ring.intCast_zero]
    have := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) (show a ≤ 0 by omega)) (Std.le_of_lt h0)
    rw [Ring.intCast_zero] at this
    unfold Near at *
    constructor <;> grind

/-! ### The series -/

theorem part_le {X B : K} (l : -B ≤ X) (r : X ≤ B) {g : Nat} (hg : 1 ≤ g) : -B ≤ X / ((g : Int) : K) ∧ X / ((g : Int) : K) ≤ B := by
  have c := le_cast (K := K) (show (1 : Int) ≤ g by omega)
  rw [Ring.intCast_one] at c
  have i := inv_le c
  have := mul_bound l r (show -1 ≤ 1 / ((g : Int) : K) by grind) i.2
  constructor <;> grind

theorem rest_moves {f : Nat → Nat} (hf : ∀ j, 1 ≤ j → 1 ≤ f j) {X Y d : K} (x1 : -(1 / 32) ≤ X) (x2 : X ≤ 1 / 32) (y1 : -(1 / 32) ≤ Y) (y2 : Y ≤ 1 / 32) (n : Near X Y d) (r : Nat) :
    ∀ k, Near (rest f X k r) (rest f Y k r) (3 * d) := by
  have d0 : 0 ≤ d := by unfold Near at n; grind
  induction r with
  | zero => intro k; unfold rest Near; constructor <;> grind
  | succ r ih =>
    intro k
    have i := ih (k + 1)
    have s := rest_small hf (X := X) (by grind) (by grind) r (k + 1)
    have p := part_le n.1 n.2 (hf (k + 1) (by omega))
    have q := part_le y1 y2 (hf (k + 1) (by omega))
    have a := mul_bound p.1 p.2 (show -2 ≤ 1 + rest f X (k + 1) r by grind) (show 1 + rest f X (k + 1) r ≤ 2 by grind)
    have b := mul_bound q.1 q.2 i.1 i.2
    show Near (X / ((f (k + 1) : Int) : K) * (1 + rest f X (k + 1) r)) (Y / ((f (k + 1) : Int) : K) * (1 + rest f Y (k + 1) r)) (3 * d)
    unfold Near at *
    have e : (X - Y) / ((f (k + 1) : Int) : K) = X / ((f (k + 1) : Int) : K) - Y / ((f (k + 1) : Int) : K) := by
      simp only [Field.div_eq_mul_inv]; grind
    rw [e] at a
    clear e p q s ih x1 x2 y1 y2 n
    generalize X / ((f (k + 1) : Int) : K) = px at *
    generalize Y / ((f (k + 1) : Int) : K) = py at *
    generalize rest f X (k + 1) r = R at *
    generalize rest f Y (k + 1) r = S at *
    constructor <;> grind

theorem factor_pos {g : Nat} (hg : 1 ≤ g) (j : Nat) (hj : 1 ≤ j) : 2 ≤ sincFactor g j := by
  unfold sincFactor sinTerm
  have a := Nat.mul_le_mul (show 2 ≤ 2 * j by omega) (show 1 ≤ 2 * j + 1 by omega)
  have b := Nat.mul_le_mul hg a
  omega

theorem square_under {W U : Nat} {h : K} (hW : 64 ≤ W) (u : Unit W h) (lU : U < 2 ^ (W - 15)) :
    0 ≤ val h U ∧ val h U ≤ 1 / 32768 ∧ val h U * val h U ≤ 1 / 1073741824 ∧ val h (U * U / 2 ^ W) * 2 ^ 30 ≤ 1 := by
  have x0 := val_nonneg u U
  have x1 := val_mono u (Nat.le_of_lt lU)
  have e : val h (2 ^ (W - 15)) * 2 ^ 15 = 1 := by
    have o := u.one
    unfold val; rw [cast_nat_pow]
    have : (2 : K) ^ W = 2 ^ (W - 15) * 2 ^ 15 := by rw [← Semiring.pow_add]; congr 1; omega
    rw [this] at o; grind
  have x1 : val h U ≤ 1 / 32768 := by grind
  have q := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
  have n := productF_near u (A := U) (B := U)
  refine ⟨x0, x1, by grind, by grind⟩

theorem good_sinc {g n m U : Nat} {h : K} (hg : 1 ≤ g) (hm : 2 ≤ m) (n4 : 4 ≤ n) (u : Unit (64 * n) h) (lU : U < 2 ^ (64 * n - 15)) :
    LoopGood (sincFactor g) (-1) n 30 m (U * U / 2 ^ (64 * n)) h := by
  have s := (square_under (by omega) u lU).2.2.2
  refine ⟨u, by grind, s, Or.inr ?_, ?_, fun j hj => factor_pos hg j (by omega), hm⟩
  · rw [Ring.intCast_neg, Ring.intCast_one]
  · have := factor_pos hg 1 (by omega); omega

/-- The loop gives sin y / y, for y with g y^2 = u^2. -/
theorem series_sinc (t : IsTrig sn cs) {g n m U : Nat} {h : K} (hg : 1 ≤ g) (hm : 2 ≤ m) (n4 : 4 ≤ n) (u : Unit (64 * n) h) (lU : U < 2 ^ (64 * n - 15))
    {y : K} (y0 : 0 < y) (y1 : y ≤ 1) (hy : y * y * ((g : Int) : K) = val h U * val h U) :
    Near ((sumLoop (sincFactor g) (-1) n 30 m (U * U / 2 ^ (64 * n)) (terms (sincFactor g) 30 (64 * n : Nat) 1 0 - 1) 0 1 : K) * h) (sn y / y) (26 * h) := by
  have pos : ∀ j, 0 < j → 0 < sincFactor g j := fun j hj => by have := factor_pos hg j hj; omega
  obtain ⟨n1, nw⟩ := terms_spec (q := 30) (w := ((64 * n : Nat) : Int)) pos (by omega) 1 (by omega) 0 rfl (by omega)
  generalize terms (sincFactor g) 30 ((64 * n : Nat) : Int) 1 0 = N at *
  have l := series_loop (good_sinc hg hm n4 u lU) N
  obtain ⟨x0, x1, x2, x3⟩ := square_under (by omega) u lU
  have hp := u.pos
  have gp := cast_pos (K := K) hg
  have v := productF_near u (A := U) (B := U)
  have v0 := val_nonneg u (U * U / 2 ^ (64 * n))
  have xx := OrderedRing.mul_nonneg x0 x0
  have mv := rest_moves (f := sincFactor g) (fun j hj => pos j hj) (X := ((-1 : Int) : K) * val h (U * U / 2 ^ (64 * n))) (Y := -(val h U * val h U)) (d := h)
    (by rw [Ring.intCast_neg, Ring.intCast_one]; grind) (by rw [Ring.intCast_neg, Ring.intCast_one]; grind) (by grind) (by grind)
    (by rw [Ring.intCast_neg, Ring.intCast_one]; unfold Near; constructor <;> grind) (N - 1) 0
  rw [rest_sum, rest_sum] at mv
  -- the terms are those of the sine
  have cast : ∀ j, ((sincFactor g j : Int) : K) = ((g : Int) : K) * ((sinTerm j : Int) : K) := by
    intro j; unfold sincFactor; rw [Int.natCast_mul, Ring.intCast_mul]
  have er : (fun j : Nat => -(val h U * val h U) / ((sincFactor g j : Int) : K)) = sincRatio y := by
    funext j
    unfold sincRatio
    rw [cast, ← hy, ← Field.div_div_left]
    congr 1
    have : ((g : Int) : K) * ((g : Int) : K)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    rw [Field.div_eq_mul_inv]; grind
  have er2 : ratio (K := K) (sincFactor g) (-(U * U : Int)) (2 * (64 * n)) = sincRatio y := by
    rw [← er]
    funext j
    unfold ratio
    have o := u.one
    have e : (h * h) * (2 : K) ^ (2 * (64 * n)) = 1 := by
      rw [show 2 * (64 * n) = 64 * n + 64 * n by omega, Semiring.pow_add]; grind
    have e : ((2 : K) ^ (2 * (64 * n)))⁻¹ = h * h := by
      have p := pow_pos (K := K) (2 * (64 * n))
      have q : (2 : K) ^ (2 * (64 * n)) * ((2 : K) ^ (2 * (64 * n)))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      generalize ((2 : K) ^ (2 * (64 * n)))⁻¹ = i at *
      generalize (2 : K) ^ (2 * (64 * n)) = G at *
      clear er cast mv l nw v v0 xx hy
      grind
    rw [← Field.div_div_left, Ring.intCast_neg, Ring.intCast_mul, Field.div_eq_mul_inv _ ((2 : K) ^ (2 * (64 * n))), e]
    congr 1
    unfold val; grind
  rw [er] at mv
  have p := prod_le (K := K) pos (-(U * U : Int)) (2 * (64 * n)) N
  rw [er2, show (-(U * U : Int)).natAbs = U * U by rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (U * U)] at p
  have lU2 : len (U * U) ≤ ((2 * (64 * n) : Nat) : Int) - 30 := by
    by_cases U0 : U * U = 0
    · rw [U0, show len 0 = 0 by decide]; omega
    · have a := (len_le (show 0 < U * U by omega)).1
      have b : U * U < 2 ^ (2 * (64 * n) - 30) := by
        rw [show 2 * (64 * n) - 30 = (64 * n - 15) + (64 * n - 15) by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le lU (Nat.le_of_lt lU) (Nat.two_pow_pos _)
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt a b)
      omega
  have mz := zpow_mono (K := K) (show -((((2 * (64 * n) : Nat) : Int) - len (U * U)) * N + lens (sincFactor g) N) ≤ -((64 * n : Nat) : Int) by
    have := Int.mul_le_mul_of_nonneg_right (show (30 : Int) ≤ ((2 * (64 * n) : Nat) : Int) - len (U * U) by omega) (show (0 : Int) ≤ N by omega)
    omega)
  rw [← unit_is u] at mz
  have s := sinc_near t y0 y1 (n := N) (t := h) (by grind) (by grind)
  have last : sum (sincRatio y) 0 N = sum (sincRatio y) 0 (N - 1) + prod (sincRatio y) 0 N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rfl
  clear er er2 cast hy xx v v0
  unfold Near at *
  constructor <;> grind

theorem over_self {x y : K} (h : 0 < y) : x / y * y = x := by rw [Field.div_mul_cancel]; grind

theorem sinc_range (t : IsTrig sn cs) {y : K} (y0 : 0 < y) (y1 : y ≤ 1) : 0 ≤ sn y / y ∧ sn y / y ≤ 1 := by
  have s := sin_small t (Std.le_of_lt y0) y1
  have e := over_self (x := sn y) y0
  constructor <;> apply le_of_mul y0 <;> rw [e] <;> grind

theorem sinF_near (t : IsTrig sn cs) {n m U : Nat} {h : K} (hm : 2 ≤ m) (n4 : 4 ≤ n) (u : Unit (64 * n) h) (lU : U < 2 ^ (64 * n - 15)) :
    Near (val h (sinF n m U)) (sn (val h U)) (2 * h) := by
  have hp := u.pos
  obtain ⟨x0, x1, -, -⟩ := square_under (by omega) u lU
  unfold sinF
  by_cases U0 : U = 0
  · subst U0
    rw [Nat.mul_zero, Nat.zero_div, show val h 0 = 0 by unfold val; rw [Int.natCast_zero, Ring.intCast_zero]; grind, sin_zero t]
    unfold Near; constructor <;> grind
  have xp : 0 < val h U := by
    have := val_mono u (show 1 ≤ U by omega)
    rw [val_one] at this; grind
  have s := series_sinc t (g := 1) (by decide) hm n4 u lU xp (by grind) (by rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one]; grind)
  have r := sinc_range t xp (by grind)
  have s := nat_near hp r.1 s
  have m := times_near u (B := U) (y := val h U) (ey := 0) s (by unfold Near; constructor <;> grind) (show -1 ≤ sn (val h U) / val h U by grind) r.2 x1
  rw [over_self xp] at m
  exact more_near m (by grind)

theorem versineF_near (t : IsTrig sn cs) {n m U : Nat} {h : K} (hm : 2 ≤ m) (n4 : 4 ≤ n) (u : Unit (64 * n) h) (lU : U < 2 ^ (64 * n - 15)) :
    Near (val h (versineF n m U)) (1 - cs (val h U)) (3 * h) := by
  have hp := u.pos
  have hs := u.small
  obtain ⟨x0, x1, x2, x3⟩ := square_under (by omega) u lU
  unfold versineF
  dsimp only
  by_cases U0 : U = 0
  · subst U0
    simp only [Nat.mul_zero, Nat.zero_div]
    rw [show val h 0 = 0 by unfold val; rw [Int.natCast_zero, Ring.intCast_zero]; grind, t.one]
    unfold Near; constructor <;> grind
  have xp : 0 < val h U := by
    have := val_mono u (show 1 ≤ U by omega)
    rw [val_one] at this; grind
  have s0 := series_sinc t (g := 4) (y := val h U / 2) (by decide) hm n4 u lU (by grind) (by grind) (by rw [show (((4 : Nat) : Int) : K) = 4 from Ring.intCast_ofNat 4]; grind)
  have r := sinc_range t (y := val h U / 2) (by grind) (by grind)
  have s := nat_near hp r.1 s0
  clear s0
  have o := over_self (x := sn (val h U / 2)) (y := val h U / 2) (by grind)
  generalize (sumLoop (sincFactor 4) (-1) n 30 m (U * U / 2 ^ (64 * n)) (terms (sincFactor 4) 30 ((64 * n : Nat) : Int) 1 0 - 1) 0 1).toNat = D at *
  have v := productF_near u (A := U) (B := U)
  have xx := OrderedRing.mul_nonneg x0 x0
  rw [cos_half t]
  generalize U * U / 2 ^ (64 * n) = V at *
  have p1 := times_near u (B := V) (y := val h U * val h U) (ey := 1) (b := 1 / 1073741824) s (by unfold Near; constructor <;> grind) (show -1 ≤ sn (val h U / 2) / (val h U / 2) by grind) r.2 (by grind)
  have p1 := more_near p1 (f := 3 * h) (by grind)
  have sx := OrderedRing.mul_le_mul_of_nonneg_right r.2 xx
  have p2 := times_near u (B := D * V / 2 ^ (64 * n)) (ey := 3) (b := 1 / 10000) s p1 (show -1 ≤ sn (val h U / 2) / (val h U / 2) by grind) r.2 (by unfold Near at p1; grind)
  generalize D * (D * V / 2 ^ (64 * n)) / 2 ^ (64 * n) = P at *
  have c1 := val_mono u (show P / 2 * 2 ≤ P by omega)
  have c2 := val_mono u (show P ≤ P / 2 * 2 + 1 by omega)
  rw [val_add, val_one, val_mul, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2] at c2
  rw [val_mul, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2] at c1
  have e : sn (val h U / 2) / (val h U / 2) * (sn (val h U / 2) / (val h U / 2) * (val h U * val h U)) = 4 * (sn (val h U / 2) * sn (val h U / 2)) := by
    generalize sn (val h U / 2) / (val h U / 2) = σ at *
    rw [← o]; grind
  rw [e] at p2
  clear s r o v xx p1 sx x0 x1 x2 x3 e xp
  unfold Near at *
  constructor <;> grind

/-! ### sin t and cos t -/

/-- One turn: the sizes q and 1/2 give q/2. -/
theorem turnF_near (t : IsTrig sn cs) {W : Nat} {h q e : K} (u : Unit W h) (q0 : 0 ≤ q) {a b : Nat × Nat} {α β : K}
    (a1 : Near (val h a.1) (sn α * q) (e * h)) (a2 : Near (val h a.2) (cs α * q) (e * h))
    (b1 : Near (val h b.1) (sn β / 2) (33 / 32 * h)) (b2 : Near (val h b.2) (cs β / 2) (33 / 32 * h)) (l1 : val h b.1 ≤ 1 / 2) (l2 : val h b.2 ≤ 1 / 2)
    (c : 1 / 2 ≤ cs (α + β)) (big : (e + q * (33 / 16) + 2) * h ≤ q / 4) :
    Near (val h (turnF W a b).1) (sn (α + β) * (q / 2)) ((e + q * (33 / 16) + 2) * h) ∧
    Near (val h (turnF W a b).2) (cs (α + β) * (q / 2)) ((e + q * (33 / 16) + 2) * h) ∧ a.1 * b.1 / 2 ^ W ≤ a.2 * b.2 / 2 ^ W := by
  have ua := trig_unit t α
  have m : ∀ {x : K}, -1 ≤ x ∧ x ≤ 1 → -q ≤ x * q ∧ x * q ≤ q := by
    intro x hx
    have := mul_bound hx.1 hx.2 (show -q ≤ q by grind) (Std.IsPreorder.le_refl _)
    constructor <;> grind
  have s := m ua.1
  have k := m ua.2
  have p1 := times_near u a1 b2 s.1 s.2 l2
  have p2 := times_near u a2 b1 k.1 k.2 l1
  have p3 := times_near u a2 b2 k.1 k.2 l2
  have p4 := times_near u a1 b1 s.1 s.2 l1
  have cq := OrderedRing.mul_le_mul_of_nonneg_right c q0
  rw [t.addC] at cq
  have le : a.1 * b.1 / 2 ^ W ≤ a.2 * b.2 / 2 ^ W := le_of_val u (by unfold Near at p3 p4; grind)
  unfold turnF
  dsimp only
  rw [val_add, val_sub h le, t.addS, t.addC]
  clear a1 a2 b1 b2 l1 l2 ua m s k c cq
  unfold Near at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, le⟩ <;> clear le <;> grind

theorem cos_above (t : IsTrig sn cs) {x : K} (l : 0 ≤ x) (r : x ≤ 13 / 16) : 1 / 2 ≤ cs x := by
  have s := sin_small t (y := x / 2) (by grind) (by grind)
  have a := OrderedRing.mul_le_mul_of_nonneg_left s.2 s.1
  have b := OrderedRing.mul_le_mul_of_nonneg_right s.2 (show 0 ≤ x / 2 by grind)
  have c := OrderedRing.mul_le_mul_of_nonneg_left (show x / 2 ≤ 13 / 32 by grind) (show 0 ≤ x / 2 by grind)
  rw [cos_half t]
  grind

theorem tablesF_near (t : IsTrig sn cs) {n T : Nat} {h : K} (n4 : 4 ≤ n) (n72 : n ≤ 72) (u : Unit (64 * n) h) (ht : T < 26 * 2 ^ (64 * n - 5)) :
    ∃ θ : K, val h T = θ + val h (T % 2 ^ (64 * n - 15)) ∧ 0 ≤ θ ∧ θ ≤ 13 / 16 ∧
      Near (val h (tablesF n T).1) (sn θ * (1 / 8)) (7 * h) ∧ Near (val h (tablesF n T).2) (cs θ * (1 / 8)) (7 * h) := by
  have wl : 64 * n ≤ 4608 := by omega
  have hs := u.small
  have hp := u.pos
  have i1 : T / 2 ^ (64 * n - 5) < 26 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have j1 := Nat.mod_lt (T / 2 ^ (64 * n - 10)) (show 0 < 32 by decide)
  have l1 := Nat.mod_lt (T / 2 ^ (64 * n - 15)) (show 0 < 32 by decide)
  have vt : val h T = (((T / 2 ^ (64 * n - 5) : Nat) : Int) * (2 : K) ^ (-(5 : Nat) : Int) + ((T / 2 ^ (64 * n - 10) % 32 : Nat) : Int) * (2 : K) ^ (-(10 : Nat) : Int) +
      ((T / 2 ^ (64 * n - 15) % 32 : Nat) : Int) * (2 : K) ^ (-(15 : Nat) : Int)) + val h (T % 2 ^ (64 * n - 15)) := by
    have c : ∀ b : Nat, b ≤ 64 * n → (2 : K) ^ (-(b : Int)) = 2 ^ (64 * n - b) * h := by
      intro b hb
      rw [unit_is u, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
    rw [c 5 (by omega), c 10 (by omega), c 15 (by omega)]
    conv => lhs; rw [digits_of (W := 64 * n) (T := T) (by omega)]
    rw [val_add, val_add, val_add, val_mul, val_mul, val_mul, cast_nat_pow, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  have top : val h T ≤ 13 / 16 := by
    have a := val_mono u (Nat.le_of_lt ht)
    have e : val h (26 * 2 ^ (64 * n - 5)) * 32 = 26 := by
      have o := u.one
      have p : (2 : K) ^ (64 * n) = 2 ^ (64 * n - 5) * 32 := by
        rw [show (32 : K) = 2 ^ (5 : Nat) by grind, ← Semiring.pow_add]; congr 1; omega
      rw [p] at o
      rw [val_mul, cast_nat_pow]; unfold val
      rw [show (((26 : Nat) : Int) : K) = 26 from Ring.intCast_ofNat 26]; grind
    grind
  obtain ⟨s15, s10, s5⟩ := trigSteps_near t
  have p5 := zpow_pos (K := K) (-(5 : Nat) : Int)
  have p10 := zpow_pos (K := K) (-(10 : Nat) : Int)
  have p15 := zpow_pos (K := K) (-(15 : Nat) : Int)
  have pos : ∀ (k : Nat) {z : K}, 0 < z → 0 ≤ ((k : Int) : K) * z := fun k z hz => OrderedRing.mul_nonneg (nat_cast_nonneg k) (Std.le_of_lt hz)
  have a0 := pos (T / 2 ^ (64 * n - 5)) p5
  have b0 := pos (T / 2 ^ (64 * n - 10) % 32) p10
  have c0 := pos (T / 2 ^ (64 * n - 15) % 32) p15
  have u0 := val_nonneg u (T % 2 ^ (64 * n - 15))
  -- the numbers in the tables
  have small : ∀ {i : Nat} (E : Nat), i < 32 → 5 ^ 32 * E ≤ 2 ^ 224 → 5 ^ i * E ≤ 2 ^ 224 := fun E hi l =>
    Nat.le_trans (Nat.mul_le_mul_right E (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi))) l
  have ta := tabFTrig32 _ i1
  have tb := tabFTrig1024 _ j1
  have tc := tabFTrig32768 _ l1
  rw [Bool.and_eq_true] at ta tb tc
  have ua := trigUp_near t (by decide) s5.1 s5.2 stepsIn.2.2 (T / 2 ^ (64 * n - 5))
  have ub := trigUp_near t (by decide) s10.1 s10.2 stepsIn.2.1 (T / 2 ^ (64 * n - 10) % 32)
  have uc := trigUp_near t (by decide) s15.1 s15.2 stepsIn.1 (T / 2 ^ (64 * n - 15) % 32)
  have ea := small (5 ^ 64) (show T / 2 ^ (64 * n - 5) < 32 by omega) (by decide)
  have eb := small (5 ^ 32) j1 (by decide)
  have ec := small 1 l1 (by decide)
  have na := And.intro (half_near wl u ea ua.1 ta.1) (half_near wl u ea ua.2 ta.2)
  have nb := And.intro (half_near wl u eb ub.1 tb.1) (half_near wl u eb ub.2 tb.2)
  have nc := And.intro (half_near wl u ec uc.1 tc.1) (half_near wl u ec uc.2 tc.2)
  have one : ∀ {A : Nat}, A ≤ 2 ^ 4607 → val h (A / 2 ^ (4608 - 64 * n)) ≤ 1 / 2 := by
    intro A hA
    have := cut_small wl u (A := A) (a := 1) (b := 2) (by omega)
    rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2] at this
    grind
  have zb := sizesTrig.2.1 _ j1
  have zc := sizesTrig.2.2 _ l1
  refine ⟨_, vt, by grind, by grind, ?_⟩
  unfold tablesF
  dsimp only
  clear ta tb tc ua ub uc ea eb ec s15 s10 s5 small
  generalize (((T / 2 ^ (64 * n - 5) : Nat) : Int) : K) * (2 : K) ^ (-(5 : Nat) : Int) = α at *
  generalize (((T / 2 ^ (64 * n - 10) % 32 : Nat) : Int) : K) * (2 : K) ^ (-(10 : Nat) : Int) = β at *
  generalize (((T / 2 ^ (64 * n - 15) % 32 : Nat) : Int) : K) * (2 : K) ^ (-(15 : Nat) : Int) = γ at *
  have r1 := turnF_near t u (q := 1 / 2) (e := 33 / 32) (α := α) (β := β)
    (a := (fixedSin32.getD (T / 2 ^ (64 * n - 5)) 0 / 2 ^ (4608 - 64 * n), fixedCos32.getD (T / 2 ^ (64 * n - 5)) 0 / 2 ^ (4608 - 64 * n)))
    (b := (fixedSin1024.getD (T / 2 ^ (64 * n - 10) % 32) 0 / 2 ^ (4608 - 64 * n), fixedCos1024.getD (T / 2 ^ (64 * n - 10) % 32) 0 / 2 ^ (4608 - 64 * n)))
    (by grind) (by rw [show sn α * (1 / 2) = sn α / 2 by grind]; exact na.1) (by rw [show cs α * (1 / 2) = cs α / 2 by grind]; exact na.2) nb.1 nb.2 (one zb.1) (one zb.2)
    (cos_above t (by grind) (by grind)) (by grind)
  generalize turnF (64 * n) (fixedSin32.getD (T / 2 ^ (64 * n - 5)) 0 / 2 ^ (4608 - 64 * n), fixedCos32.getD (T / 2 ^ (64 * n - 5)) 0 / 2 ^ (4608 - 64 * n))
    (fixedSin1024.getD (T / 2 ^ (64 * n - 10) % 32) 0 / 2 ^ (4608 - 64 * n), fixedCos1024.getD (T / 2 ^ (64 * n - 10) % 32) 0 / 2 ^ (4608 - 64 * n)) = p at *
  have r2 := turnF_near t u (q := 1 / 4) (e := 65 / 16) (α := α + β) (β := γ) (a := p)
    (b := (fixedSin32768.getD (T / 2 ^ (64 * n - 15) % 32) 0 / 2 ^ (4608 - 64 * n), fixedCos32768.getD (T / 2 ^ (64 * n - 15) % 32) 0 / 2 ^ (4608 - 64 * n)))
    (by grind) (by rw [show sn (α + β) * (1 / 4) = sn (α + β) * (1 / 2 / 2) by grind]; exact more_near r1.1 (by grind))
    (by rw [show cs (α + β) * (1 / 4) = cs (α + β) * (1 / 2 / 2) by grind]; exact more_near r1.2.1 (by grind)) nc.1 nc.2 (one zc.1) (one zc.2)
    (cos_above t (by grind) (by grind)) (by grind)
  rw [show (1 / 4 / 2 : K) = 1 / 8 by grind] at r2
  exact ⟨more_near r2.1 (by grind), more_near r2.2.1 (by grind)⟩

/-- And no difference is negative. -/
theorem trigPartF_near (t : IsTrig sn cs) {n T : Nat} {h : K} (n4 : 4 ≤ n) (n72 : n ≤ 72) (u : Unit (64 * n) h) (ht : T < 26 * 2 ^ (64 * n - 5)) :
    Near (val h (trigPartF n T).1) (sn (val h T) * (1 / 8)) (10 * h) ∧ Near (val h (trigPartF n T).2) (cs (val h T) * (1 / 8)) (10 * h) ∧
    let m := groups (2 * terms (sincFactor 1) 30 (64 * n : Nat) 1 0)
    let a := sinF n m (T % 2 ^ (64 * n - 15))
    let b := versineF n m (T % 2 ^ (64 * n - 15))
    let p := tablesF n T
    p.1 * b / 2 ^ (64 * n) ≤ p.1 ∧ p.2 * b / 2 ^ (64 * n) ≤ p.2 ∧ p.1 * a / 2 ^ (64 * n) ≤ p.2 - p.2 * b / 2 ^ (64 * n) := by
  have hs := u.small
  have hp := u.pos
  have lu := Nat.mod_lt T (Nat.two_pow_pos (64 * n - 15))
  obtain ⟨θ, vt, h0, h1, ns, nc⟩ := tablesF_near t n4 n72 u ht
  have hm := groups_two (2 * terms (sincFactor 1) 30 ((64 * n : Nat) : Int) 1 0) 2 (Nat.le_refl _)
  have na := sinF_near t hm n4 u lu
  have nb := versineF_near t hm n4 u lu
  obtain ⟨x0, x1, x2, -⟩ := square_under (by omega) u lu
  have sx := sin_small t x0 (by grind)
  have sh := sin_small t (y := val h (T % 2 ^ (64 * n - 15)) / 2) (by grind) (by grind)
  have cx := cos_half t (val h (T % 2 ^ (64 * n - 15)))
  have sq := mul_bound (a := sn (val h (T % 2 ^ (64 * n - 15)) / 2)) (b := sn (val h (T % 2 ^ (64 * n - 15)) / 2)) (A := 1 / 65536) (B := 1 / 65536) (by grind) (by grind) (by grind) (by grind)
  have us := trig_unit t θ
  have ct := cos_above t h0 h1
  rw [vt, t.addS, t.addC]
  unfold trigPartF
  dsimp only
  generalize sinF n (groups (2 * terms (sincFactor 1) 30 ((64 * n : Nat) : Int) 1 0)) (T % 2 ^ (64 * n - 15)) = A at *
  generalize versineF n (groups (2 * terms (sincFactor 1) 30 ((64 * n : Nat) : Int) 1 0)) (T % 2 ^ (64 * n - 15)) = B at *
  generalize tablesF n T = p at *
  generalize val h (T % 2 ^ (64 * n - 15)) = x at *
  have A1 : val h A ≤ 1 / 16384 := by unfold Near at na; grind
  have B1 : val h B ≤ 1 / 16384 := by unfold Near at nb; grind
  have q1 := more_near (times_near u (a := 1 / 8) ns nb (by grind) (by grind) B1) (f := 3 / 2 * h) (by grind)
  have q2 := more_near (times_near u (a := 1 / 8) nc na (by grind) (by grind) A1) (f := 3 / 2 * h) (by grind)
  have q3 := more_near (times_near u (a := 1 / 8) nc nb (by grind) (by grind) B1) (f := 3 / 2 * h) (by grind)
  have q4 := more_near (times_near u (a := 1 / 8) ns na (by grind) (by grind) A1) (f := 3 / 2 * h) (by grind)
  have hb : B ≤ 2 ^ (64 * n) := le_of_val u (by rw [val_all u]; grind)
  have d1 : ∀ P : Nat, P * B / 2 ^ (64 * n) ≤ P := fun P => Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right P hb)
  have c0 := val_nonneg u p.2
  have w1 : val h (p.2 * B / 2 ^ (64 * n)) ≤ 1 / 8192 := by
    have a := (productF_near u (A := p.2) (B := B)).2
    have b := OrderedRing.mul_le_mul_of_nonneg_left B1 c0
    unfold Near at nc; grind
  have w2 : val h (p.1 * A / 2 ^ (64 * n)) ≤ 1 / 8192 := by
    have a := (productF_near u (A := p.1) (B := A)).2
    have b := OrderedRing.mul_le_mul_of_nonneg_left A1 (val_nonneg u p.1)
    unfold Near at ns; grind
  have d2 : p.1 * A / 2 ^ (64 * n) ≤ p.2 - p.2 * B / 2 ^ (64 * n) := le_of_val u (by rw [val_sub h (d1 _)]; unfold Near at nc; grind)
  rw [val_add, val_sub h (d1 _), val_sub h d2, val_sub h (d1 _)]
  refine ⟨?_, ?_, d1 _, d1 _, d2⟩
  all_goals
  clear w1 w2 d1 d2 hb A1 B1 sq cx sh sx na nb vt us ct x0 x1 x2 h0 h1 lu ht
  unfold Near at *
  constructor <;> grind

/-! ### Quarter turns -/

/-- pi/2, as the table has it for n limbs -/
def tableQF (n : Nat) : K := ((2 * (quarterFixed / 2 ^ (4608 - 64 * n)) : Nat) : Int) * 2 ^ (-((64 * n + 64 : Nat) : Int))

theorem table_turnF (t : IsTrig sn cs) {n : Nat} (n72 : n ≤ 72) {h : K} (u : Unit (64 * n) h) : IsTurn sn cs h (tableQF n) := by
  have b := bothF_sound t (by omega) tabFTurn
  have hp := u.pos
  have hs := u.small
  rw [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_neg, Ring.intCast_one, cast_pow] at b
  have tiny : 1 ≤ h / 34359738368 * 2 ^ 4645 := by
    have a := zpow_mono (K := K) (show (0 : Int) ≤ -((64 * n : Nat) : Int) + (4645 - 35) by omega)
    rw [Field.zpow_zero, Field.zpow_add two_ne, ← unit_is u, show ((2 : K) ^ (4645 - 35 : Int)) = 2 ^ (4610 : Nat) from Field.zpow_natCast 2 4610] at a
    rw [show (2 : K) ^ 4645 = 2 ^ 4610 * 2 ^ 35 by rw [← Semiring.pow_add]]
    grind
  have p := pow_pos (K := K) 4645
  -- the digits that are cut off
  have cut : 0 ≤ ((2 * quarterFixed : Nat) : Int) * (2 : K) ^ (-4672 : Int) - tableQF n ∧ ((2 * quarterFixed : Nat) : Int) * (2 : K) ^ (-4672 : Int) - tableQF n ≤ h / 9223372036854775808 := by
    have q1 := Nat.div_mul_le_self quarterFixed (2 ^ (4608 - 64 * n))
    have q2 := Nat.le_of_lt (Nat.lt_div_mul_add (a := quarterFixed) (Nat.two_pow_pos (4608 - 64 * n)))
    unfold tableQF
    generalize quarterFixed / 2 ^ (4608 - 64 * n) = D at *
    generalize quarterFixed = L at *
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
    rw [Semiring.mul_assoc, e1] at q1
    rw [Semiring.right_distrib, Semiring.mul_assoc, e1] at q2
    rw [Int.natCast_mul, Ring.intCast_mul, Int.natCast_mul, Ring.intCast_mul, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2]
    rw [e2] at q1 q2 ⊢
    constructor <;> grind
  generalize ((2 * quarterFixed : Nat) : Int) * (2 : K) ^ (-4672 : Int) = P at *
  have m := near_angle t (x := tableQF n) (y := P) (t := h / 9223372036854775808) (by grind) cut.2 (by grind)
  have s1 : -(h / 34359738368) ≤ sn P - 1 := le_of_mul p (by grind)
  have s2 : sn P - 1 ≤ h / 34359738368 := le_of_mul p (by grind)
  have c1 : -(h / 34359738368) ≤ cs P := le_of_mul p (by grind)
  have c2 : cs P ≤ h / 34359738368 := le_of_mul p (by grind)
  clear b tiny p cut
  unfold IsTurn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

theorem quartersF_near {n : Nat} (n4 : 4 ≤ n) {h : K} (u : Unit (64 * n) h) {V : Nat} (lv : V < 2 ^ (64 * n + 20)) {k T : Nat} {b : Bool} (r : quartersF n V = (k, b, T)) :
    k ≤ 2 ^ 20 ∧ -h ≤ val h V - (((k : Int) : K) * tableQF n + if b then -val h T else val h T) ∧
    val h V - (((k : Int) : K) * tableQF n + if b then -val h T else val h T) ≤ 0 := by
  unfold quartersF at r
  dsimp only at r
  have kl : (V / 2 ^ (64 * n - 40) * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 ≤ 2 ^ 20 := by
    have : V / 2 ^ (64 * n - 40) < 2 ^ 60 := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 64 * n - 40 + 60 = 64 * n + 20 by omega]; exact lv
    omega
  generalize (V / 2 ^ (64 * n - 40) * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 = q at *
  have p := pow_pos (K := K) 64
  have tl : ((q : Int) : K) * tableQF n * 2 ^ 64 = val h (2 * q * (quarterFixed / 2 ^ (4608 - 64 * n))) := by
    unfold tableQF
    generalize quarterFixed / 2 ^ (4608 - 64 * n) = L
    have c : (2 : K) ^ (-((64 * n + 64 : Nat) : Int)) * 2 ^ (64 : Nat) = h := by
      rw [unit_is u, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
    unfold val
    rw [show 2 * q * L = q * (2 * L) by rw [Nat.mul_comm 2 q, Nat.mul_assoc], Int.natCast_mul q, Ring.intCast_mul, ← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (2 * q * (quarterFixed / 2 ^ (4608 - 64 * n))) (2 ^ 64))
  have b := val_mono u (show 2 * q * (quarterFixed / 2 ^ (4608 - 64 * n)) ≤ (2 * q * (quarterFixed / 2 ^ (4608 - 64 * n)) / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  generalize 2 * q * (quarterFixed / 2 ^ (4608 - 64 * n)) / 2 ^ 64 = H at *
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  split at r
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h g]; simp only [Bool.false_eq_true, ite_false]; constructor <;> grind
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h (show V ≤ H by omega)]; simp only [ite_true]; constructor <;> grind

/-! ### sin x and cos x -/

theorem limbs_least (p : Int) : 4 ≤ limbsFor p := by unfold limbsFor; omega

theorem trigF_near (t : IsTrig sn cs) {x : Ball} {p : Int} {z : Ball × Ball} (r : trigF x p = some z) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) z.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) z.2 := by
  unfold trigF at r
  have n4 := limbs_least (p + Max.max 0 (-(len x.m.natAbs + x.e)))
  dsimp only at r
  generalize limbsFor (p + Max.max 0 (-(len x.m.natAbs + x.e))) = n at *
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, -, lx, n72⟩ := g
  have u := unit_of (K := K) (n := 64 * n) (by omega)
  have ho := unit_is u
  generalize (2 : K) ^ (-((64 * n : Nat)) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  split at r
  case isFalse => cases r
  next ht =>
  have l1 : 1 ≤ len x.m.natAbs := by unfold len; split <;> omega
  have lv : shift x.m.natAbs (x.e + (64 * n : Nat)) < 2 ^ (64 * n + 20) := by
    have l := lt_len x.m.natAbs
    unfold shift
    split
    · have : x.m.natAbs * 2 ^ (x.e + (64 * n : Nat)).toNat < 2 ^ (len x.m.natAbs).toNat * 2 ^ (x.e + (64 * n : Nat)).toNat :=
        Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    · refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l ?_)
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have sq := shift_near (K := K) x.m.natAbs (x.e + (64 * n : Nat))
  generalize shift x.m.natAbs (x.e + (64 * n : Nat)) = V at *
  rcases hq : quartersF n V with ⟨k, b, T⟩
  rw [hq] at r ht
  dsimp only at r ht
  obtain ⟨kl, d1, d2⟩ := quartersF_near n4 u lv hq
  have pn := trigPartF_near t n4 n72 u ht
  generalize trigPartF n T = P at *
  cases r
  -- the middle without its sign
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + (64 * n : Nat)) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, Field.zpow_natCast 2 (64 * n)]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sq.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sq.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  rw [show ((V : Int) : K) * h = val h V from rfl] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have tn := turned_near t u (table_turnF t n72 u) kl (if b then -val h T else val h T)
  have na := near_angle t (x := ((k : Int) : K) * tableQF n + if b then -val h T else val h T) (y := ((x.m.natAbs : Int) : K) * 2 ^ x.e) (t := h)
    (by grind) (by grind) (by grind)
  clear d1 d2 s1 s2 ax sq hq
  have w : ∀ i : Int, (i : K) * 2 ^ (3 - ((64 * n : Nat) : Int)) = 4 * ((i : K) * (2 * h)) := by
    intro i
    rw [show 3 - ((64 * n : Nat) : Int) = ((3 : Nat) : Int) + -((64 * n : Nat) : Int) by omega, Field.zpow_add two_ne, ← unit_is u, Field.zpow_natCast 2 3]
    grind
  -- what the balls say
  have ball : ∀ (m : Int) (v : K), -(100 * h) ≤ 4 * ((m : K) * (2 * h)) - v → 4 * ((m : K) * (2 * h)) - v ≤ 100 * h → Holds v { m := m, r := 64, e := 3 - (64 * n : Nat) } := by
    intro m v a b
    unfold Holds
    dsimp only
    rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((64 : Nat) : Int) : K) = 64 from Ring.intCast_ofNat 64]
    constructor <;> grind
  have both : let r := turned k (if b then -(P.1 : Int) else P.1) P.2
      (-(100 * h) ≤ 4 * ((r.1 : K) * (2 * h)) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.1 : K) * (2 * h)) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 100 * h) ∧
      (-(100 * h) ≤ 4 * ((r.2 : K) * (2 * h)) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.2 : K) * (2 * h)) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 100 * h) := by
    have q1 : (((if b then -(P.1 : Int) else (P.1 : Int)) : Int) : K) * (2 * h) = 2 * if b then -val h P.1 else val h P.1 := by
      split
      · rw [Ring.intCast_neg]; unfold val; grind
      · unfold val; grind
    have q2 : ((P.2 : Int) : K) * (2 * h) = 2 * val h P.2 := by unfold val; grind
    have q3 : sn (if b then -val h T else val h T) = if b then -sn (val h T) else sn (val h T) := by split <;> first | exact t.odd _ | rfl
    have q4 : cs (if b then -val h T else val h T) = cs (val h T) := by split <;> first | exact t.even _ | rfl
    obtain ⟨p1, p2, -⟩ := pn
    unfold Near at p1 p2
    have q5 : -(80 * h) ≤ 4 * (2 * if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ∧
        4 * (2 * if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ≤ 80 * h := by
      split <;> constructor <;> grind
    have q6 : -(80 * h) ≤ 4 * (2 * val h P.2) - cs (val h T) ∧ 4 * (2 * val h P.2) - cs (val h T) ≤ 80 * h := by constructor <;> grind
    rw [q3, q4] at tn
    rw [← q1] at q5
    rw [← q2] at q6
    have two : h ≤ 2 * h := by grind
    have r := turned_ball (h := 2 * h) (E := 80 * h) q6 q5 ⟨widen tn.1 two, widen tn.2 two⟩ ⟨widen na.1 two, widen na.2 two⟩
    exact ⟨widen r.1 (by grind), widen r.2 (by grind)⟩
  dsimp only at both
  generalize turned k (if b then -(P.1 : Int) else P.1) P.2 = r at *
  dsimp only
  by_cases neg : x.m < 0
  · simp only [neg, ite_true]
    rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg, show -(x.m : K) * 2 ^ x.e = -((x.m : K) * 2 ^ x.e) by grind, t.odd, t.even] at both
    refine ⟨ball _ _ ?_ ?_, ball _ _ both.2.1 both.2.2⟩ <;> rw [Ring.intCast_neg] <;> grind
  · simp only [neg, ite_false]
    rw [show (x.m.natAbs : Int) = x.m by omega] at both
    exact ⟨ball _ _ both.1.1 both.1.2, ball _ _ both.2.1 both.2.2⟩

theorem any_trig_near (t : IsTrig sn cs) {x : Ball} {p : Int} {z : Ball × Ball} (r : anyTrig x p = some z) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) z.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) z.2 := by
  unfold anyTrig at r
  split at r
  · next y hy => cases r; exact trig_near t hy
  · split at r
    · next y hy => cases r; exact trig256_near t hy
    · exact trigF_near t r

theorem sinCos_sound (t : IsTrig sn cs) {x : K} {a : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) {c : Ball × Ball}
    (r : sinCos a p = .ok c) : Holds (sn x) c.1 ∧ Holds (cs x) c.2 := by
  unfold sinCos at r
  split at r
  · next z hz =>
    split at r
    · cases r
    next r1 =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    obtain ⟨d, hd, r⟩ := bind_ok r
    have n := any_trig_near t hz
    exact trigRest_sound t r1 hx ⟨round_sound n.1 hy, round_sound n.2 hd⟩ r
  · exact sinCosLong_sound t hp hx r

theorem sin_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : sin a p = .ok c) : Holds (sn x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).1 (lit_sound 0) r
  rwa [Ring.intCast_zero, show sn x + 0 = sn x by grind] at this

theorem cos_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : cos a p = .ok c) : Holds (cs x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).2 (lit_sound 0) r
  rwa [Ring.intCast_zero, show cs x + 0 = cs x by grind] at this

end
end Edoxa.Ball
