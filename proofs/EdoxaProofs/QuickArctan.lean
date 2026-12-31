/-
`arctan` of `precise` for up to 112 bits (edoxac/runtime/quick.h), and `arctan` for all.

|x| is b / a with numbers a and b below 1. Some t near the arc tangent of the smaller by the larger one is found with whole numbers of 64 bits, a table and four
terms; y is t, or pi/2 - t if x is above 1. The point (a, b), turned back by y, is (d, e), and arctan |x| is y + e/d, wrong by at most |e/d|^3
(`arctan_step`). Nothing is assumed of t: that e is small and d is not is tested. Nor of pi: `turned_near` says what the number of the table does.

* `turned_back`       the errors of d and e
* `quotient_near`     that of e/d
* `turn_free`         whatever t is, the number computed from it is near arctan x
* `arctan_near_quick` arctan x for the middle of a ball
* `arctan_sound`      **if x is in the ball a, and `arctan` of a gives a ball, then arctan x is in it**

`check.sh` compares the balls with those of the runtime.
-/
import EdoxaProofs.Arctan
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- arctan (i/64) 2^62. -/
def arctanNear64 : List Int := [
  0x0000000000000000, 0x00fffaaadddb94d6, 0x01ffd55bba97624b, 0x02ff7030861b453f,
  0x03feab76e59fbd39, 0x04fd67c39f15675b, 0x05fb860980bc43a3, 0x06f8e7af9bc1f0df,
  0x07f56ea6ab0bdb72, 0x08f0fd7d821b9372, 0x09eb77746331362c, 0x0ae4c08f1f6134f0,
  0x0bdcbda5e72d8113, 0x0cd35474b643130e, 0x0dc86ba949305102, 0x0ebbeaef902b9b39,
  0x0fadbafc96406eb1, 0x109dc597d8636259, 0x118bf5a30bf17826, 0x1278372057ef45be,
  0x1362773707ebcbcd, 0x144aa436c2af09a9, 0x1530ad9951cd49db, 0x1614840309cfe196,
  0x16f61941e4def08e, 0x17d5604b63b3f75a, 0x18b24d394a1b256e, 0x198cd5454d6b1868,
  0x1a64eec3cc23fcb7, 0x1b3a911da65c6c6c, 0x1c0db4c94ec9ef8d, 0x1cde53432c135097,
  0x1dac670561bb4f69, 0x1e77eb7f175a3444, 0x1f40dd0b541417cc, 0x200738e783481726,
  0x20cafd29b6619f8b, 0x218c28b6b687b419, 0x224abb37f7a551ed, 0x2306b5117cf826e3,
  0x23c01757bdfd67e7, 0x2476e3c5993cd439, 0x252b1cb2611c61be, 0x25dcc5080d9794e3,
  0x268be0399c6f7688, 0x27387239a82e336e, 0x27e27f713d2de87b, 0x288a0cb6f2b6ab82,
  0x292f1f464d3dc249, 0x29d1bcb76dd808a5, 0x2a71eaf7120c3d72, 0x2b0fb03ee65f75a8,
  0x2bab130e2d363020, 0x2c441a22baf71bdb, 0x2cdacc7247c10da4, 0x2d6f3124167b312c,
  0x2e014f8af08c679d, 0x2e912f1f751c1e0c, 0x2f1ed77aba62bca0, 0x2faa50513f4126ab,
  0x3033a16e2b149990, 0x30bad2aed9858a2d, 0x313febfeafe3ef55, 0x31c2f5533980bb85,
  0x3243f6a8885a308d]

/-- arctan (V / U) 2^128 for V <= U, about. -/
def arctanStart (U V : Nat) : Nat :=
  let i := (V / 2 ^ 32 * 64 + U / 2 ^ 33) / (U / 2 ^ 32)
  let times := fun (x y : Int) => x * y / 2 ^ 62
  let w : Int := ((((V * 64 : Nat) : Int) - (U * i : Nat)) * 2 ^ 54).tdiv (((U * 64 + V * i) / 2 ^ 8 : Nat) : Int)
  let v := times w w
  let s := 2 ^ 62 / 3 - times v (2 ^ 62 / 5 - times v (2 ^ 62 / 7))
  (arctanNear64.getD i 0 + (w - times w (times v s))).toNat * 2 ^ 66

/-- arctan (B / A) 2^128, from T for t. -/
def arctanPart (A B : Nat) (over : Bool) (T : Nat) : Option Int :=
  let P := trigPart T
  let S := if over then P.2 else P.1
  let C := if over then P.1 else P.2
  let D := high A C + high B S
  let E : Int := (high B C : Nat) - (high A S : Nat)
  let y : Int := if over then (2 * quarter / 2 ^ 64 : Nat) - T else T
  let Q : Int := (E.natAbs * 2 ^ 128 / D : Nat)
  let z := y + if E < 0 then -Q else Q
  if T < 26 * 2 ^ 123 ∧ 31 * 2 ^ 120 ≤ D ∧ E.natAbs < 2 ^ 82 ∧ 0 ≤ z then some z else none

/-- arctan of the middle, if it is for this. -/
def quickArctan (x : Ball) (p : Int) : Option Ball :=
  let m := x.m.natAbs
  let l := len m + x.e
  if 4 ≤ p ∧ p ≤ 112 ∧ m ≠ 0 ∧ len m ≤ 120 ∧ -2 ^ 40 ≤ x.e ∧ x.e ≤ 2 ^ 40 ∧ l ≤ 64 ∧ p - 116 ≤ l then
    let j := Max.max l 1
    let A := 2 ^ (128 - j).toNat
    let B := shift m (x.e + 128 - j)
    let T := if A < B then arctanStart (B / 2 ^ 64) (A / 2 ^ 64) else arctanStart (A / 2 ^ 64) (B / 2 ^ 64)
    match arctanPart A B (decide (A < B)) T with
    | some z => some { m := if x.m < 0 then -z else z, r := 320, e := -128 }
    | none => none
  else none

/-- `arctan`. -/
def arctan (x : Ball) (p : Int) : Result Ball :=
  if 0 < len x.r + x.e then .error .tooFew
  else if len x.r ≤ 32 then
    match quickArctan x p with
    | some z => do
      let z ← round z (p + 8)
      arctanRest x z p
    | none => arctanLong x p
  else arctanLong x p

/-! ### The number from t -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {sn cs : K → K}

/-- The point (a, g) turned back by y, from b for g and s, c for a quarter of the sine and the cosine. -/
theorem turned_back {h a b g s c sy cy D E F : K} (hp : 0 < h) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (b0 : 0 ≤ b) (b1 : b ≤ 1) (g1 : b ≤ g) (g2 : g ≤ b + h)
    (s1 : -(73 * h) ≤ 4 * s - sy) (s2 : 4 * s - sy ≤ 73 * h) (c1 : -(73 * h) ≤ 4 * c - cy) (c2 : 4 * c - cy ≤ 73 * h)
    (us : -1 ≤ sy ∧ sy ≤ 1) (uc : -1 ≤ cy ∧ cy ≤ 1) (d1 : a * c + b * s - 6 * h ≤ D) (d2 : D ≤ a * c + b * s)
    (e1 : b * c - 3 * h ≤ E) (e2 : E ≤ b * c) (f1 : a * s - 3 * h ≤ F) (f2 : F ≤ a * s) :
    (-(135 * h) ≤ 4 * D - (a * cy + g * sy) ∧ 4 * D - (a * cy + g * sy) ≤ 135 * h) ∧
    (-(123 * h) ≤ 4 * (E - F) - (g * cy - a * sy) ∧ 4 * (E - F) - (g * cy - a * sy) ≤ 123 * h) := by
  have p1 := mul_bound (a := a) (b := 4 * c - cy) (A := 1 / 2) (B := 73 * h) (by grind) a1 c1 c2
  have p2 := mul_bound (a := a) (b := 4 * s - sy) (A := 1 / 2) (B := 73 * h) (by grind) a1 s1 s2
  have p3 := mul_bound (a := b) (b := 4 * s - sy) (A := 1) (B := 73 * h) (by grind) b1 s1 s2
  have p4 := mul_bound (a := b) (b := 4 * c - cy) (A := 1) (B := 73 * h) (by grind) b1 c1 c2
  have p5 := mul_bound (a := g - b) (b := sy) (A := h) (B := 1) (by grind) (by grind) us.1 us.2
  have p6 := mul_bound (a := g - b) (b := cy) (A := h) (B := 1) (by grind) (by grind) uc.1 uc.2
  clear s1 s2 c1 c2 us uc a0 a1 b0 b1 g1 g2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- e/d from E/D, both quarters, and q for that. -/
theorem quotient_near {h d e D E q : K} (hp : 0 < h) (hh : 340282366920938463463374607431768211456 * h = 1) (l : 31 / 256 ≤ D)
    (d1 : -(135 * h) ≤ 4 * D - d) (d2 : 4 * D - d ≤ 135 * h) (e1 : -(123 * h) ≤ 4 * E - e) (e2 : 4 * E - e ≤ 123 * h)
    (E1 : -(1 / 70368744177664) ≤ E) (E2 : E ≤ 1 / 70368744177664) (q1 : -(h * D) ≤ q * D - E) (q2 : q * D - E ≤ h * D) :
    0 < d ∧ (-(9 / 70368744177664) ≤ e / d ∧ e / d ≤ 9 / 70368744177664) ∧ (-(256 * h) ≤ q - e / d ∧ q - e / d ≤ 256 * h) := by
  have h1 : h ≤ 1 / 1237940039285380274899124224 := by grind
  clear hh
  have d0 : 12 / 25 ≤ d := by grind
  have dp : 0 < d := by grind
  have ue : e / d * d = e := by grind
  generalize e / d = u at *
  have u1 : -(9 / 70368744177664) ≤ u := by
    apply le_of_mul dp
    rw [ue]
    have := OrderedRing.mul_le_mul_of_nonneg_left d0 (show (0 : K) ≤ 9 / 70368744177664 by grind)
    grind
  have u2 : u ≤ 9 / 70368744177664 := by
    apply le_of_mul dp
    rw [ue]
    have := OrderedRing.mul_le_mul_of_nonneg_left d0 (show (0 : K) ≤ 9 / 70368744177664 by grind)
    grind
  have m := mul_bound (a := u) (b := 4 * D - d) (A := 1 / 1000) (B := 135 * h) (by grind) (by grind) d1 d2
  have Dp : 0 < D := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt hp)
  refine ⟨dp, ⟨u1, u2⟩, ⟨?_, ?_⟩⟩ <;>
  · apply le_of_mul Dp
    clear u1 u2 E1 E2 d1 d2 d0 dp h1 l
    grind

/-- The quotient of whole numbers. -/
theorem floor_near {h : K} (u : Unit128 h) {N D : Nat} (l : 0 < D) :
    val h (N * 2 ^ 128 / D) * val h D ≤ val h N ∧ val h N ≤ (val h (N * 2 ^ 128 / D) + h) * val h D := by
  have o := u.one
  have p := Std.le_of_lt u.pos
  have a := val_mono u (Nat.div_mul_le_self (N * 2 ^ 128) D)
  have b := val_mono u (show N * 2 ^ 128 ≤ (N * 2 ^ 128 / D + 1) * D by
    have := Nat.lt_div_mul_add (a := N * 2 ^ 128) l
    rw [Nat.add_mul, Nat.one_mul]; omega)
  generalize N * 2 ^ 128 / D = Q at *
  have a := OrderedRing.mul_le_mul_of_nonneg_right a p
  have b := OrderedRing.mul_le_mul_of_nonneg_right b p
  rw [val_mul, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have e : ∀ v : K, v * ((D : Int) : K) * h = v * val h D := by intro v; unfold val; grind
  rw [e] at a b
  rw [show val h N * 2 ^ 128 * h = val h N by grind] at a b
  exact ⟨a, b⟩

/-- pi/2 of the table. -/
theorem quarter_near {h : K} (u : Unit128 h) :
    val h (2 * quarter / 2 ^ 64) ≤ tableP ∧ tableP ≤ val h (2 * quarter / 2 ^ 64) + h ∧ (3 / 2 : K) ≤ tableP ∧ (tableP : K) ≤ 8 / 5 := by
  have o := u.one
  have p := pow_pos (K := K) 64
  have tl : (tableP : K) * 2 ^ 64 = val h (2 * quarter) := by
    have c : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(128 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(128 : Nat) : Int) * 2 ^ 128 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableP val
    rw [← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (2 * quarter) (2 ^ 64))
  have b := val_mono u (show 2 * quarter ≤ (2 * quarter / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  have l1 := val_mono u (show 3 * 2 ^ 191 ≤ 2 * quarter by decide)
  have l2 := val_mono u (show 5 * (2 * quarter) ≤ 2 ^ 195 by decide)
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  rw [← tl] at l1
  rw [Nat.mul_comm 5, val_mul, ← tl, show ((5 : Nat) : Int) = 5 by rfl, show ((5 : Int) : K) = 5 from Ring.intCast_ofNat 5] at l2
  rw [show 3 * 2 ^ 191 = 2 ^ 128 * (3 * 2 ^ 63) by decide, val_mul, val_all u, show (((3 * 2 ^ 63 : Nat) : Int) : K) = 27670116110564327424 from Ring.intCast_ofNat _] at l1
  rw [show 2 ^ 195 = 2 ^ 128 * 2 ^ 67 by decide, val_mul, val_all u, cast_nat_pow] at l2
  refine ⟨a, b, ?_, ?_⟩ <;> apply le_of_mul p <;> grind

/-- The number is near v = arctan x, whatever T is. -/
theorem turn_free (t : IsTrig sn cs) {h : K} (u : Unit128 h) {A B : Nat} (hA : 2 * A ≤ 2 ^ 128) (hB : B ≤ 2 ^ 128) (A0 : 0 < A) {over : Bool} {T : Nat} {z : Int}
    (r : arctanPart A B over T = some z) {x v : K} (g1 : val h B ≤ x * val h A) (g2 : x * val h A ≤ val h B + h)
    (tv : sn v = x * cs v) (cv : 0 < cs v) (v1 : -(8 / 5) ≤ v) (v2 : v ≤ 8 / 5) :
    -(320 * h) ≤ (z : K) * h - v ∧ (z : K) * h - v ≤ 320 * h := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  unfold arctanPart at r
  dsimp only at r
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at r
  obtain ⟨⟨ht, hD, hE, -⟩, rfl⟩ := r
  have pn := trigPart_near t u ht
  have qn := quarter_near u
  have tn := turned_near t u (table_turn t u) (k := 1) (by decide) (-val h T)
  have T0 := val_nonneg u T
  have T1 := val_mono u (Nat.le_of_lt ht)
  rw [show 26 * 2 ^ 123 = 2 ^ 128 / 32 * 26 by decide, val_mul, show (((26 : Nat) : Int) : K) = 26 from Ring.intCast_ofNat 26] at T1
  have T2 : val h (2 ^ 128 / 32) * 32 = 1 := by
    have e : val h (2 ^ 128 / 32 * 32) = 1 := by rw [show 2 ^ 128 / 32 * 32 = 2 ^ 128 by decide]; exact val_all u
    rwa [val_mul, show (((32 : Nat) : Int) : K) = 32 from Ring.intCast_ofNat 32] at e
  -- the angle
  obtain ⟨y, hy⟩ : ∃ y : K, y = if over then tableP - val h T else val h T := ⟨_, rfl⟩
  have near : (-(73 * h) ≤ 4 * val h (if over then (trigPart T).2 else (trigPart T).1) - sn y ∧
        4 * val h (if over then (trigPart T).2 else (trigPart T).1) - sn y ≤ 73 * h) ∧
      (-(73 * h) ≤ 4 * val h (if over then (trigPart T).1 else (trigPart T).2) - cs y ∧
        4 * val h (if over then (trigPart T).1 else (trigPart T).2) - cs y ≤ 73 * h) ∧
      (0 ≤ y ∧ y ≤ 3) ∧
      (-h ≤ (((if over then ((2 * quarter / 2 ^ 64 : Nat) : Int) - T else T) : Int) : K) * h - y ∧
        (((if over then ((2 * quarter / 2 ^ 64 : Nat) : Int) - T else T) : Int) : K) * h - y ≤ h) := by
    cases over
    · simp only [Bool.false_eq_true, ite_false] at hy ⊢
      rw [hy, show (((T : Int)) : K) * h = val h T from rfl]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
    · simp only [ite_true] at hy ⊢
      simp only [show 1 % 4 = 1 by decide, ite_true, show ¬ (1 : Nat) = 0 by decide, ite_false] at tn
      rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one, show 1 * tableP + -val h T = y by grind, t.odd, t.even] at tn
      have e : (((((2 * quarter / 2 ^ 64 : Nat) : Int) - T : Int)) : K) * h = val h (2 * quarter / 2 ^ 64) - val h T := by
        rw [Ring.intCast_sub]; unfold val; grind
      rw [e]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  clear hy pn qn tn T0 T1 T2
  generalize (if over then ((2 * quarter / 2 ^ 64 : Nat) : Int) - T else (T : Int)) = Y at *
  generalize (if over then (trigPart T).2 else (trigPart T).1) = S at *
  generalize (if over then (trigPart T).1 else (trigPart T).2) = C at *
  obtain ⟨n1, n2, y01, yn⟩ := near
  have h1 := high_near u A C
  have h2 := high_near u B S
  have h3 := high_near u B C
  have h4 := high_near u A S
  have a0 := val_nonneg u A
  have a1 := val_mono u hA
  rw [Nat.mul_comm, val_mul, val_all u, show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2] at a1
  have b1 := val_mono u hB
  rw [val_all u] at b1
  have un := trig_unit t y
  have both := turned_back (g := x * val h A) hp a0 (by grind) (val_nonneg u B) b1 g1 g2 n1.1 n1.2 n2.1 n2.2 un.1 un.2 (D := val h (high A C) + val h (high B S))
    (E := val h (high B C)) (F := val h (high A S)) (by grind) (by grind) h3.1 h3.2 h4.1 h4.2
  clear h1 h2 h3 h4 n1 n2
  have vD := val_add h (high A C) (high B S)
  rw [← vD] at both
  have ev : ((((high B C : Nat) : Int) - ((high A S : Nat) : Int) : Int) : K) * h = val h (high B C) - val h (high A S) := by
    rw [Ring.intCast_sub]; unfold val; grind
  rw [← ev] at both
  clear vD ev
  generalize ((high B C : Nat) : Int) - ((high A S : Nat) : Int) = E at *
  generalize high A C + high B S = D at *
  have hh : 340282366920938463463374607431768211456 * h = 1 := by grind
  have D1 := val_mono u hD
  rw [Nat.mul_comm, val_mul, show (((31 : Nat) : Int) : K) = 31 from Ring.intCast_ofNat 31] at D1
  have D2 : val h (2 ^ 120) * 256 = 1 := by
    have e : val h (2 ^ 120 * 256) = 1 := by rw [show 2 ^ 120 * 256 = 2 ^ 128 by decide]; exact val_all u
    rwa [val_mul, show (((256 : Nat) : Int) : K) = 256 from Ring.intCast_ofNat 256] at e
  have fl := floor_near u (N := E.natAbs) (D := D) (by omega)
  -- with the sign of E
  have el : E ≤ 2 ^ 82 ∧ -2 ^ 82 ≤ E := by omega
  have E1 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) el.1) (Std.le_of_lt hp)
  have E2 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) el.2) (Std.le_of_lt hp)
  rw [Ring.intCast_neg, cast_pow] at E2
  rw [cast_pow] at E1
  rw [show (2 : K) ^ 82 * h = 1 / 70368744177664 by grind] at E1
  rw [show -(2 : K) ^ 82 * h = -(1 / 70368744177664) by grind] at E2
  generalize E.natAbs * 2 ^ 128 / D = Q at *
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
  obtain ⟨d0, ub, qb⟩ := quotient_near hp hh (by grind) both.1.1 both.1.2 both.2.1 both.2.2 E2 E1 sg.1 sg.2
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
  have st := arctan_step t (v := v + -y) (u := w) (by grind) (by grind) cp (by rw [e1, e2, ← uw]; grind) (t := 9 / 70368744177664) ub.1 ub.2
  have cube : 9 / 70368744177664 * (9 / 70368744177664) * (9 / 70368744177664) ≤ h := by grind
  clear e1 e2 cp uv uw c0 d0 ub hh hs o un g1 g2 b1 a1 a0 a00 tv
  constructor <;> grind

/-! ### arctan x -/

/-- The arc tangent is odd. -/
theorem arctan_odd (t : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') (x : K) : at' (-x) = -at' x := by
  have a1 := ha.low x
  have a2 := ha.high x
  have b1 := ha.low (-x)
  have b2 := ha.high (-x)
  have ca := ha.pos x
  have cb := ha.pos (-x)
  have ta := ha.tan x
  have tb := ha.tan (-x)
  generalize at' x = a at *
  generalize at' (-x) = b at *
  have q := OrderedRing.mul_nonneg (square_nonneg x) (Std.le_of_lt (mul_pos ca cb))
  have c : cs (a + b) = cs a * cs b + x * x * (cs a * cs b) := by rw [t.addC, ta, tb]; grind
  have s : sn (a + b) = 0 * cs (a + b) := by rw [t.addS, ta, tb]; grind
  have p := mul_pos ca cb
  have := arctan_step t (v := a + b) (u := 0) (t := 0) (by grind) (by grind) (by grind) s (by grind) (by grind)
  grind

theorem arctan_near_quick (t : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x c : Ball} {p : Int}
    (r : quickArctan x p = some c) : Holds (at' ((x.m : K) * 2 ^ x.e)) c := by
  unfold quickArctan at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, l64, -⟩ := g
  split at r
  case h_2 => cases r
  next z hz =>
  cases r
  have u := unit128 (K := K)
  generalize hu : (2 : K) ^ (-(128 : Nat) : Int) = h at u
  obtain ⟨j, hj⟩ : ∃ j, j = Max.max (len x.m.natAbs + x.e) 1 := ⟨_, rfl⟩
  rw [← hj] at hz
  have j1 : 1 ≤ j ∧ j ≤ 64 ∧ len x.m.natAbs + x.e ≤ j := by omega
  have l := lt_len x.m.natAbs
  have hB : shift x.m.natAbs (x.e + 128 - j) ≤ 2 ^ 128 := by
    unfold shift
    split
    · have : x.m.natAbs * 2 ^ (x.e + 128 - j).toNat ≤ 2 ^ (len x.m.natAbs).toNat * 2 ^ (x.e + 128 - j).toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt l)
      rw [← Nat.pow_add] at this
      have l0 := len_nonneg x.m.natAbs
      exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.le_of_lt l) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hA : 2 * 2 ^ (128 - j).toNat ≤ 2 ^ 128 := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have vA : val h (2 ^ (128 - j).toNat) = 2 ^ (-j) := by
    unfold val
    rw [cast_nat_pow, ← hu, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
  have sq := shift_near (K := K) x.m.natAbs (x.e + 128 - j)
  have hp := u.pos
  have e : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + 128 - j) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e * 2 ^ (-j) := by
    have a : (2 : K) ^ (x.e + 128 - j) * 2 ^ (-(128 : Nat) : Int) = 2 ^ x.e * 2 ^ (-j) := by
      rw [← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    rw [hu] at a; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sq.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sq.2 (Std.le_of_lt hp)
  rw [e] at s1 s2
  have k := turn_free t u hA hB (Nat.two_pow_pos _) hz (x := ((x.m.natAbs : Int) : K) * 2 ^ x.e) (by rw [vA]; exact s1) (by rw [vA]; unfold val; grind)
    (ha.tan _) (ha.pos _) (ha.low _) (ha.high _)
  unfold Holds
  dsimp only
  rw [show (-128 : Int) = (-(128 : Nat) : Int) by rfl, hu, Ring.intCast_sub, Ring.intCast_add, show (((320 : Nat) : Int) : K) = 320 from Ring.intCast_ofNat 320]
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
  · split at r
    · next z hz =>
      obtain ⟨y, hy, r⟩ := bind_ok r
      exact arctanRest_sound h ha hx (round_sound (arctan_near_quick h ha hz) hy) r
    · exact arctanLong_sound h ha hp hx r
  · exact arctanLong_sound h ha hp hx r

end
end Edoxa.Ball
