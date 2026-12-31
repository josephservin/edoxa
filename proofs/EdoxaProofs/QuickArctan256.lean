/-
`arctan` of `precise` for up to 244 bits (edoxac/runtime/quick256.h), and `arctan` for all.

The steps are those of QuickArctan.lean with 256 bits behind the point. The t for the last step comes from two others: the guess with 64 bits, and one step
with 128. Nothing is assumed of it, for that e is small and d is not is tested. The error is below 540 units of 2^-256.

* `turned_back256`     the errors of d and e
* `quotient_near256`   that of e/d
* `turn_free256`       whatever t is, the number computed from it is near arctan x
* `arctan_near256`     arctan x for the middle of a ball
* `arctan_sound`       **if x is in the ball a, and `arctan` of a gives a ball, then arctan x is in it**

`check.sh` compares the balls with those of the runtime.
-/
import EdoxaProofs.QuickArctan
import EdoxaProofs.QuickTrig256
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 400

/-! ### The model -/

/-- arctan (B / A) 2^256, from T for t. -/
def arctanPart256 (A B : Nat) (over : Bool) (T : Nat) : Option Int :=
  let P := trigPart256 T
  let S := if over then P.2 else P.1
  let C := if over then P.1 else P.2
  let D := high256 A C + high256 B S
  let E : Int := (high256 B C : Nat) - (high256 A S : Nat)
  let y : Int := if over then (2 * quarter320 / 2 ^ 64 : Nat) - T else T
  let Q : Int := (E.natAbs * 2 ^ 256 / D : Nat)
  let z := y + if E < 0 then -Q else Q
  if T < 26 * 2 ^ 251 ∧ 31 * 2 ^ 248 ≤ D ∧ E.natAbs < 2 ^ 144 ∧ 0 ≤ z then some z else none

/-- arctan of m 2^e, if it is for this. -/
def arctan256 (m : Nat) (e p : Int) : Option Nat :=
  let l := len m + e
  if 4 ≤ p ∧ p ≤ 244 ∧ m ≠ 0 ∧ len m ≤ 256 ∧ -2 ^ 39 ≤ e ∧ e ≤ 2 ^ 39 ∧ l ≤ 64 ∧ p - 244 ≤ l then
    let j := Max.max l 1
    let A := 2 ^ (256 - j).toNat
    let B := shift m (e + 256 - j)
    let U := (if A < B then B else A) / 2 ^ 128
    let V := (if A < B then A else B) / 2 ^ 128
    match (arctanPart U V false (arctanStart (U / 2 ^ 64) (V / 2 ^ 64))).bind fun t => arctanPart256 A B (decide (A < B)) (t.toNat * 2 ^ 128) with
    | some z => some z.toNat
    | none => none
  else none

/-- The same with the sign, as a ball. -/
def middleArctan256 (x : Ball) (p : Int) : Option Ball :=
  (arctan256 x.m.natAbs x.e p).map fun (z : Nat) => { m := if x.m < 0 then -(z : Int) else z, r := 540, e := -256 }

/-- With 128 bits, or else with 256. -/
def anyArctan (x : Ball) (p : Int) : Option Ball := match if len x.r ≤ 32 then quickArctan x p else none with
  | some z => some z
  | none => middleArctan256 x p

/-- `arctan`. -/
def arctan (x : Ball) (p : Int) : Result Ball :=
  if 0 < len x.r + x.e then .error .tooFew
  else match anyArctan x p with
    | some z => do
      let z ← round z (p + 8)
      arctanRest x z p
    | none => arctanLong x p

/-! ### The number from t -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {sn cs : K → K}

/-- The point (a, g) turned back by y, from b for g and s, c for a quarter of the sine and the cosine. -/
theorem turned_back256 {h a b g s c sy cy D E F : K} (hp : 0 < h) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (b0 : 0 ≤ b) (b1 : b ≤ 1) (g1 : b ≤ g) (g2 : g ≤ b + h)
    (s1 : -(149 * h) ≤ 4 * s - sy) (s2 : 4 * s - sy ≤ 149 * h) (c1 : -(149 * h) ≤ 4 * c - cy) (c2 : 4 * c - cy ≤ 149 * h)
    (us : -1 ≤ sy ∧ sy ≤ 1) (uc : -1 ≤ cy ∧ cy ≤ 1) (d1 : a * c + b * s - 14 * h ≤ D) (d2 : D ≤ a * c + b * s)
    (e1 : b * c - 7 * h ≤ E) (e2 : E ≤ b * c) (f1 : a * s - 7 * h ≤ F) (f2 : F ≤ a * s) :
    (-(281 * h) ≤ 4 * D - (a * cy + g * sy) ∧ 4 * D - (a * cy + g * sy) ≤ 281 * h) ∧
    (-(253 * h) ≤ 4 * (E - F) - (g * cy - a * sy) ∧ 4 * (E - F) - (g * cy - a * sy) ≤ 253 * h) := by
  have p1 := mul_bound (a := a) (b := 4 * c - cy) (A := 1 / 2) (B := 149 * h) (by grind) a1 c1 c2
  have p2 := mul_bound (a := a) (b := 4 * s - sy) (A := 1 / 2) (B := 149 * h) (by grind) a1 s1 s2
  have p3 := mul_bound (a := b) (b := 4 * s - sy) (A := 1) (B := 149 * h) (by grind) b1 s1 s2
  have p4 := mul_bound (a := b) (b := 4 * c - cy) (A := 1) (B := 149 * h) (by grind) b1 c1 c2
  have p5 := mul_bound (a := g - b) (b := sy) (A := h) (B := 1) (by grind) (by grind) us.1 us.2
  have p6 := mul_bound (a := g - b) (b := cy) (A := h) (B := 1) (by grind) (by grind) uc.1 uc.2
  clear s1 s2 c1 c2 us uc a0 a1 b0 b1 g1 g2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- e/d from E/D, both quarters, and q for that. -/
theorem quotient_near256 {h d e D E q : K} (hp : 0 < h) (hh : 115792089237316195423570985008687907853269984665640564039457584007913129639936 * h = 1) (l : 31 / 256 ≤ D)
    (d1 : -(281 * h) ≤ 4 * D - d) (d2 : 4 * D - d ≤ 281 * h) (e1 : -(253 * h) ≤ 4 * E - e) (e2 : 4 * E - e ≤ 253 * h)
    (E1 : -(1 / 5192296858534827628530496329220096) ≤ E) (E2 : E ≤ 1 / 5192296858534827628530496329220096) (q1 : -(h * D) ≤ q * D - E) (q2 : q * D - E ≤ h * D) :
    0 < d ∧ (-(9 / 5192296858534827628530496329220096) ≤ e / d ∧ e / d ≤ 9 / 5192296858534827628530496329220096) ∧ (-(525 * h) ≤ q - e / d ∧ q - e / d ≤ 525 * h) := by
  have h1 : h ≤ 1 / 1606938044258990275541962092341162602522202993782792835301376 := by grind
  clear hh
  have d0 : 12 / 25 ≤ d := by grind
  have dp : 0 < d := by grind
  have ue : e / d * d = e := by grind
  generalize e / d = u at *
  have u1 : -(9 / 5192296858534827628530496329220096) ≤ u := by
    apply le_of_mul dp
    rw [ue]
    have := OrderedRing.mul_le_mul_of_nonneg_left d0 (show (0 : K) ≤ 9 / 5192296858534827628530496329220096 by grind)
    grind
  have u2 : u ≤ 9 / 5192296858534827628530496329220096 := by
    apply le_of_mul dp
    rw [ue]
    have := OrderedRing.mul_le_mul_of_nonneg_left d0 (show (0 : K) ≤ 9 / 5192296858534827628530496329220096 by grind)
    grind
  have m := mul_bound (a := u) (b := 4 * D - d) (A := 1 / 1000000) (B := 281 * h) (by grind) (by grind) d1 d2
  have Dp : 0 < D := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt hp)
  refine ⟨dp, ⟨u1, u2⟩, ⟨?_, ?_⟩⟩ <;>
  · apply le_of_mul Dp
    clear u1 u2 E1 E2 d1 d2 d0 dp h1 l
    grind

/-- pi/2 of the table. -/
theorem quarter_near256 {h : K} (u : Unit 256 h) :
    val h (2 * quarter320 / 2 ^ 64) ≤ tableP320 ∧ tableP320 ≤ val h (2 * quarter320 / 2 ^ 64) + h ∧ (3 / 2 : K) ≤ tableP320 ∧ (tableP320 : K) ≤ 8 / 5 := by
  have o := u.one
  have p := pow_pos (K := K) 64
  have tl : (tableP320 : K) * 2 ^ 64 = val h (2 * quarter320) := by
    have c : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(256 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(256 : Nat) : Int) * 2 ^ 256 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableP320 val
    rw [← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (2 * quarter320) (2 ^ 64))
  have b := val_mono u (show 2 * quarter320 ≤ (2 * quarter320 / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  have l1 := val_mono u (show 3 * 2 ^ 319 ≤ 2 * quarter320 by decide)
  have l2 := val_mono u (show 5 * (2 * quarter320) ≤ 2 ^ 323 by decide)
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  rw [← tl] at l1
  rw [Nat.mul_comm 5, val_mul, ← tl, show ((5 : Nat) : Int) = 5 by rfl, show ((5 : Int) : K) = 5 from Ring.intCast_ofNat 5] at l2
  rw [show 3 * 2 ^ 319 = 2 ^ 256 * (3 * 2 ^ 63) by decide, val_mul, val_all u, show (((3 * 2 ^ 63 : Nat) : Int) : K) = 27670116110564327424 from Ring.intCast_ofNat _] at l1
  rw [show 2 ^ 323 = 2 ^ 256 * 2 ^ 67 by decide, val_mul, val_all u, cast_nat_pow] at l2
  refine ⟨a, b, ?_, ?_⟩ <;> apply le_of_mul p <;> grind

/-- The number is near v = arctan x, whatever T is. -/
theorem turn_free256 (t : IsTrig sn cs) {h : K} (u : Unit 256 h) {A B : Nat} (hA : 2 * A ≤ 2 ^ 256) (hB : B ≤ 2 ^ 256) (A0 : 0 < A) {over : Bool} {T : Nat} {z : Int}
    (r : arctanPart256 A B over T = some z) {x v : K} (g1 : val h B ≤ x * val h A) (g2 : x * val h A ≤ val h B + h)
    (tv : sn v = x * cs v) (cv : 0 < cs v) (v1 : -(8 / 5) ≤ v) (v2 : v ≤ 8 / 5) :
    -(540 * h) ≤ (z : K) * h - v ∧ (z : K) * h - v ≤ 540 * h := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  unfold arctanPart256 at r
  dsimp only at r
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at r
  obtain ⟨⟨ht, hD, hE, -⟩, rfl⟩ := r
  have pn := trigPart256_near t u ht
  have qn := quarter_near256 u
  have tn := turned_near t u (table_turn256 t u) (k := 1) (by decide) (-val h T)
  have T0 := val_nonneg u T
  have T1 := val_mono u (Nat.le_of_lt ht)
  rw [show 26 * 2 ^ 251 = 2 ^ 256 / 32 * 26 by decide, val_mul, show (((26 : Nat) : Int) : K) = 26 from Ring.intCast_ofNat 26] at T1
  have T2 : val h (2 ^ 256 / 32) * 32 = 1 := by
    have e : val h (2 ^ 256 / 32 * 32) = 1 := by rw [show 2 ^ 256 / 32 * 32 = 2 ^ 256 by decide]; exact val_all u
    rwa [val_mul, show (((32 : Nat) : Int) : K) = 32 from Ring.intCast_ofNat 32] at e
  -- the angle
  obtain ⟨y, hy⟩ : ∃ y : K, y = if over then tableP320 - val h T else val h T := ⟨_, rfl⟩
  have near : (-(149 * h) ≤ 4 * val h (if over then (trigPart256 T).2 else (trigPart256 T).1) - sn y ∧
        4 * val h (if over then (trigPart256 T).2 else (trigPart256 T).1) - sn y ≤ 149 * h) ∧
      (-(149 * h) ≤ 4 * val h (if over then (trigPart256 T).1 else (trigPart256 T).2) - cs y ∧
        4 * val h (if over then (trigPart256 T).1 else (trigPart256 T).2) - cs y ≤ 149 * h) ∧
      (0 ≤ y ∧ y ≤ 3) ∧
      (-h ≤ (((if over then ((2 * quarter320 / 2 ^ 64 : Nat) : Int) - T else T) : Int) : K) * h - y ∧
        (((if over then ((2 * quarter320 / 2 ^ 64 : Nat) : Int) - T else T) : Int) : K) * h - y ≤ h) := by
    cases over
    · simp only [Bool.false_eq_true, ite_false] at hy ⊢
      rw [hy, show (((T : Int)) : K) * h = val h T from rfl]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
    · simp only [ite_true] at hy ⊢
      simp only [show 1 % 4 = 1 by decide, ite_true, show ¬ (1 : Nat) = 0 by decide, ite_false] at tn
      rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one, show 1 * tableP320 + -val h T = y by grind, t.odd, t.even] at tn
      have e : (((((2 * quarter320 / 2 ^ 64 : Nat) : Int) - T : Int)) : K) * h = val h (2 * quarter320 / 2 ^ 64) - val h T := by
        rw [Ring.intCast_sub]; unfold val; grind
      rw [e]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  clear hy pn qn tn T0 T1 T2
  generalize (if over then ((2 * quarter320 / 2 ^ 64 : Nat) : Int) - T else (T : Int)) = Y at *
  generalize (if over then (trigPart256 T).2 else (trigPart256 T).1) = S at *
  generalize (if over then (trigPart256 T).1 else (trigPart256 T).2) = C at *
  obtain ⟨n1, n2, y01, yn⟩ := near
  have h1 := high256_near u A C
  have h2 := high256_near u B S
  have h3 := high256_near u B C
  have h4 := high256_near u A S
  have a0 := val_nonneg u A
  have a1 := val_mono u hA
  rw [Nat.mul_comm, val_mul, val_all u, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2] at a1
  have b1 := val_mono u hB
  rw [val_all u] at b1
  have un := trig_unit t y
  have both := turned_back256 (g := x * val h A) hp a0 (by grind) (val_nonneg u B) b1 g1 g2 n1.1 n1.2 n2.1 n2.2 un.1 un.2 (D := val h (high256 A C) + val h (high256 B S))
    (E := val h (high256 B C)) (F := val h (high256 A S)) (by grind) (by grind) h3.1 h3.2 h4.1 h4.2
  clear h1 h2 h3 h4 n1 n2
  have vD := val_add h (high256 A C) (high256 B S)
  rw [← vD] at both
  have ev : ((((high256 B C : Nat) : Int) - ((high256 A S : Nat) : Int) : Int) : K) * h = val h (high256 B C) - val h (high256 A S) := by
    rw [Ring.intCast_sub]; unfold val; grind
  rw [← ev] at both
  clear vD ev
  generalize ((high256 B C : Nat) : Int) - ((high256 A S : Nat) : Int) = E at *
  generalize high256 A C + high256 B S = D at *
  have hh : 115792089237316195423570985008687907853269984665640564039457584007913129639936 * h = 1 := by grind
  have D1 := val_mono u hD
  rw [Nat.mul_comm, val_mul, show (((31 : Nat) : Int) : K) = 31 from Ring.intCast_ofNat 31] at D1
  have D2 : val h (2 ^ 248) * 256 = 1 := by
    have e : val h (2 ^ 248 * 256) = 1 := by rw [show 2 ^ 248 * 256 = 2 ^ 256 by decide]; exact val_all u
    rwa [val_mul, show (((256 : Nat) : Int) : K) = 256 from Ring.intCast_ofNat 256] at e
  have fl := floor_near u (N := E.natAbs) (D := D) (by omega)
  -- with the sign of E
  have el : E ≤ 2 ^ 144 ∧ -2 ^ 144 ≤ E := by omega
  have E1 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) el.1) (Std.le_of_lt hp)
  have E2 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) el.2) (Std.le_of_lt hp)
  rw [Ring.intCast_neg, cast_pow] at E2
  rw [cast_pow] at E1
  rw [show (2 : K) ^ 144 * h = 1 / 5192296858534827628530496329220096 by grind] at E1
  rw [show -(2 : K) ^ 144 * h = -(1 / 5192296858534827628530496329220096) by grind] at E2
  generalize E.natAbs * 2 ^ 256 / D = Q at *
  have goal : (((Y + if E < 0 then -(Q : Int) else (Q : Int) : Int)) : K) * h = (Y : K) * h + if E < 0 then -val h Q else val h Q := by
    rw [Ring.intCast_add]; split
    · rw [Ring.intCast_neg]; unfold val; grind
    · unfold val; grind
  have sg : -(h * val h D) ≤ (if E < 0 then -val h Q else val h Q) * val h D - (E : K) * h ∧
      (if E < 0 then -val h Q else val h Q) * val h D - (E : K) * h ≤ h * val h D := by
    have D0 := OrderedRing.mul_nonneg (Std.le_of_lt hp) (val_nonneg u D)
    split
    · next n =>
      have : val h E.natAbs = -((E : K) * h) := by unfold val; rw [show ((E.natAbs : Nat) : Int) = -E by omega, Ring.intCast_neg]; grind
      rw [this] at fl
      constructor <;> grind
    · next n =>
      have : val h E.natAbs = (E : K) * h := by unfold val; rw [show ((E.natAbs : Nat) : Int) = E by omega]
      rw [this] at fl
      constructor <;> grind
  rw [goal]
  clear goal fl el
  generalize (if E < 0 then -val h Q else val h Q) = q at *
  have a00 : 0 < val h A := by
    have := val_mono u (show 1 ≤ A by omega)
    rw [val_one] at this; grind
  obtain ⟨d0, ub, qb⟩ := quotient_near256 hp hh (by grind) both.1.1 both.1.2 both.2.1 both.2.2 E2 E1 sg.1 sg.2
  clear both sg E1 E2 D1 D2
  -- turned back by y
  have c0 : 0 < cs y + x * sn y := by
    apply Classical.byContradiction
    intro n
    have := OrderedRing.mul_nonneg a0 (show 0 ≤ -(cs y + x * sn y) by grind)
    grind
  have e1 : cs (v + -y) = cs v * (cs y + x * sn y) := by rw [t.addC, t.odd, t.even, tv]; grind
  have e2 : sn (v + -y) = cs v * (x * cs y - sn y) := by rw [t.addS, t.odd, t.even, tv]; grind
  have cp : 0 < cs (v + -y) := by rw [e1]; exact mul_pos cv c0
  have uv : (x * val h A * cs y - val h A * sn y) / (val h A * cs y + x * val h A * sn y) * (val h A * cs y + x * val h A * sn y) =
      x * val h A * cs y - val h A * sn y := by grind
  generalize (x * val h A * cs y - val h A * sn y) / (val h A * cs y + x * val h A * sn y) = w at *
  have uw : w * (cs y + x * sn y) = x * cs y - sn y := by
    have k : val h A * (w * (cs y + x * sn y) - (x * cs y - sn y)) = 0 := by grind
    have n : val h A ≠ 0 := by grind
    grind
  have st := arctan_step t (v := v + -y) (u := w) (by grind) (by grind) cp (by rw [e1, e2, ← uw]; grind) (t := 9 / 5192296858534827628530496329220096) ub.1 ub.2
  have cube : 9 / 5192296858534827628530496329220096 * (9 / 5192296858534827628530496329220096) * (9 / 5192296858534827628530496329220096) ≤ h := by grind
  clear e1 e2 cp uv uw c0 d0 ub hh hs o un g1 g2 b1 a1 a0 a00 tv
  constructor <;> grind

/-! ### arctan x -/

theorem arctan_near256 (t : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {m : Nat} {f p : Int} {z : Nat}
    (r : arctan256 m f p = some z) {h : K} (u : Unit 256 h) (hu : (2 : K) ^ (-(256 : Nat) : Int) = h) :
    -(540 * h) ≤ ((z : Int) : K) * h - at' (((m : Int) : K) * 2 ^ f) ∧ ((z : Int) : K) * h - at' (((m : Int) : K) * 2 ^ f) ≤ 540 * h := by
  unfold arctan256 at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, l64, -⟩ := g
  split at r
  case h_2 => cases r
  next y hy =>
  cases r
  obtain ⟨j, hj⟩ : ∃ j, j = Max.max (len m + f) 1 := ⟨_, rfl⟩
  rw [← hj] at hy
  have j1 : 1 ≤ j ∧ j ≤ 64 ∧ len m + f ≤ j := by omega
  obtain ⟨T, -, hz⟩ := Option.bind_eq_some_iff.mp hy
  clear hy
  have l := lt_len m
  have hB : shift m (f + 256 - j) ≤ 2 ^ 256 := by
    unfold shift
    split
    · have : m * 2 ^ (f + 256 - j).toNat ≤ 2 ^ (len m).toNat * 2 ^ (f + 256 - j).toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt l)
      rw [← Nat.pow_add] at this
      have l0 := len_nonneg m
      exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.le_of_lt l) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hA : 2 * 2 ^ (256 - j).toNat ≤ 2 ^ 256 := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have vA : val h (2 ^ (256 - j).toNat) = 2 ^ (-j) := by
    unfold val
    rw [cast_nat_pow, ← hu, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
  have sq := shift_near (K := K) m (f + 256 - j)
  have hp := u.pos
  have e : ((m : Int) : K) * 2 ^ (f + 256 - j) * h = ((m : Int) : K) * 2 ^ f * 2 ^ (-j) := by
    have a : (2 : K) ^ (f + 256 - j) * 2 ^ (-(256 : Nat) : Int) = 2 ^ f * 2 ^ (-j) := by
      rw [← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    rw [hu] at a; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sq.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sq.2 (Std.le_of_lt hp)
  rw [e] at s1 s2
  have k := turn_free256 t u hA hB (Nat.two_pow_pos _) hz (x := ((m : Int) : K) * 2 ^ f) (by rw [vA]; exact s1) (by rw [vA]; unfold val; grind)
    (ha.tan _) (ha.pos _) (ha.low _) (ha.high _)
  have y0 : 0 ≤ y := by
    unfold arctanPart256 at hz
    dsimp only at hz
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hz
    obtain ⟨⟨-, -, -, n⟩, rfl⟩ := hz
    exact n
  rwa [show ((y.toNat : Nat) : Int) = y by omega]

theorem any_arctan_near (t : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x c : Ball} {p : Int}
    (r : anyArctan x p = some c) : Holds (at' ((x.m : K) * 2 ^ x.e)) c := by
  unfold anyArctan at r
  split at r
  · next y hy =>
    cases r
    split at hy
    · exact arctan_near_quick t ha hy
    · cases hy
  unfold middleArctan256 at r
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp r
  have u := unit_of (K := K) (n := 256) (by decide)
  generalize hu : (2 : K) ^ (-(256 : Nat) : Int) = h at u
  have k := arctan_near256 t ha hz u hu
  unfold Holds
  dsimp only
  rw [show (-256 : Int) = (-(256 : Nat) : Int) by rfl, hu, Ring.intCast_sub, Ring.intCast_add, show (((540 : Nat) : Int) : K) = 540 from Ring.intCast_ofNat 540]
  by_cases n : x.m < 0
  · simp only [n, ite_true]
    rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg, show -(x.m : K) * 2 ^ x.e = -((x.m : K) * 2 ^ x.e) by grind, arctan_odd t ha] at k
    rw [Ring.intCast_neg]
    constructor <;> grind
  · simp only [n, ite_false]
    rw [show (x.m.natAbs : Int) = x.m by omega] at k
    constructor <;> grind

/-- **The ball of `arctan` holds arctan x**, for each x in the ball it was given. -/
theorem arctan_sound (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x : K} {a c : Ball} {p : Int} (hp : 0 < p)
    (hx : Holds x a) (r : arctan a p = .ok c) : Holds (at' x) c := by
  unfold arctan at r
  split at r
  · cases r
  split at r
  · next z hz =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    exact arctanRest_sound h ha hx (round_sound (any_arctan_near h ha hz) hy) r
  · exact arctanLong_sound h ha hp hx r

end
end Edoxa.Ball
