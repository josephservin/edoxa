/-
`sin` and `cos` of `precise` (lib/precise_reals.edoxa: sin, cos, sin_cos, sin_pieces, doubled).

The angle is halved K times, and what is left is cut into pieces r = h / 2^b. The sine of a piece is r (1 - r^2 / (2 3) + r^4 / (2 3 4 5) - ...),
its cosine the root of 1 - sin^2 r. The pieces are put together by the formulas for sums, and the pair is doubled K times.

* `sinc_near`     what is missing after n terms of the series is no more than the last one, for 0 < x <= 1
* `sin_small`     0 <= sin y <= y for 0 <= y <= 1
* `near_angle`    an angle that is off by d <= 1 changes sine and cosine by no more than d
* `sin_sound`, `cos_sound`   **if x is in the ball a, and `sin` (`cos`) of a gives a ball, then sin x (cos x) is in it**

The theorems hold for every pair of functions with the formulas for sums, sin odd, cos even, cos 0 = 1, and the series of sin as its limit for
0 < x <= 1 (`IsTrig`). pi is not needed.
-/
import EdoxaProofs.Exp
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- The k-th term of the series is -r^2 / (2k (2k + 1)) times the one before. -/
def sinTerm (k : Nat) : Nat := 2 * k * (2 * k + 1)

/-- Sine and cosine of a piece h / 2^b, with an error of 2^-w in the series; q is the precision. -/
def sinPiece (h b : Nat) (w q : Int) : Result (Ball × Ball) := do
  let x ← mul { m := h, r := 0, e := -(b : Int) } (← series sinTerm (-(h * h : Int)) (2 * b) (terms sinTerm (2 * (b - len h)) w 1 0) w q) q
  let z ← sqrt (← sub (lit 1) (← mul x x q) q) q
  .ok (x, z)

/-- The pair for x + y from those for x and y. -/
def turn (s c x z : Ball) (q : Int) : Result (Ball × Ball) := do
  let s1 ← add (← mul s z q) (← mul c x q) q
  let c1 ← sub (← mul c z q) (← mul s x q) q
  .ok (s1, c1)

def sinStep (h b : Nat) (w q : Int) (s c : Ball) : Result (Ball × Ball) :=
  if h = 0 then .ok (s, c) else do
    let p ← sinPiece h b w q
    turn s c p.1 p.2 q

/-- `sin_pieces`: from the pair of x to that of x + y / 2^v, where y / 2^v < 2^-a. -/
def sinPieces (y a v : Nat) (q : Int) (s c : Ball) : Result (Ball × Ball) :=
  if y = 0 then .ok (s, c)
  else
    let b := Min.min v (Max.max (a + 8) (3 * a))
    let h := y / 2 ^ (v - b)
    do
      let p ← sinStep h b (v - a) q s c
      sinPieces (y - h * 2 ^ (v - b)) b v q p.1 p.2
termination_by if y = 0 then 0 else v - a + 1
decreasing_by
  rename_i y0
  rw [ite_eq_right y0]
  split
  · omega
  · next n =>
    have : a < v := by
      apply Classical.byContradiction
      intro c
      apply n
      rw [show v - Min.min v (Max.max (a + 8) (3 * a)) = 0 by omega]
      simp
    omega

/-- `doubled`. -/
def doubled (k : Nat) (s c : Ball) (q : Int) : Result (Ball × Ball) :=
  match k with
  | 0 => .ok (s, c)
  | k + 1 => do
    let t ← add s s q
    doubled k (← mul t c q) (← sub (lit 1) (← mul t s q) q) q

/-- Sine and cosine of the middle. -/
def trigMiddle (x : Ball) (p : Int) : Result (Ball × Ball) :=
  if x.m = 0 then .ok (lit 0, lit 1)
  else if 2 * (len x.m.natAbs + x.e) ≤ -p - 8 then do
    let s ← add { x with r := 0 } { m := 0, r := 1, e := len x.m.natAbs + x.e - p - 8 } p
    let c ← add (lit 1) { m := 0, r := 1, e := -p - 8 } p
    .ok (s, c)
  else
    let b := len x.m.natAbs + x.e
    let k := Max.max 0 (b + 8)
    let w := p + 2 * k + 2 * len p.toNat + 8
    let a := k - b
    let v := w + a
    let u : Ball := { m := 0, r := 1, e := -v }
    do
      let r ← sinPieces (shift x.m.natAbs (x.e - k + v)) a.toNat v.toNat w (lit 0) (lit 1)
      let s ← add r.1 u w
      doubled k.toNat (if x.m < 0 then neg s else s) (← add r.2 u w) w

/-- `sin_cos`. -/
def sinCos (x : Ball) (p : Int) : Result (Ball × Ball) :=
  if 0 < len x.r + x.e ∨ 1048576 < len x.m.natAbs + x.e then .error .tooFew
  else do
    let z ← trigMiddle x p
    if x.r = 0 then .ok z
    else
      let s ← add z.1 { m := 0, r := x.r, e := x.e } p
      let c ← add z.2 { m := 0, r := x.r, e := x.e } p
      .ok (s, c)

def sin (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).1 (lit 0) p
def cos (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).2 (lit 0) p

/-! ### Sine and cosine -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- The ratio of two terms of the series of sin x / x. -/
def sincRatio (x : K) (j : Nat) : K := -(x * x) / ((sinTerm j : Int) : K)

structure IsTrig (sn cs : K → K) : Prop where
  addS : ∀ x y, sn (x + y) = sn x * cs y + cs x * sn y
  addC : ∀ x y, cs (x + y) = cs x * cs y - sn x * sn y
  odd : ∀ x, sn (-x) = -sn x
  even : ∀ x, cs (-x) = cs x
  one : cs 0 = 1
  lim : ∀ x, 0 < x → x ≤ 1 → ∀ ε, 0 < ε → ∃ n0, ∀ n, n0 ≤ n →
    -ε ≤ sn x - x * (1 + sum (sincRatio x) 0 n) ∧ sn x - x * (1 + sum (sincRatio x) 0 n) ≤ ε

variable {sn cs : K → K}

theorem sin_zero (h : IsTrig sn cs) : sn 0 = 0 := by
  have := h.odd 0
  rw [show -(0 : K) = 0 by grind] at this
  grind

theorem squares (h : IsTrig sn cs) (x : K) : sn x * sn x + cs x * cs x = 1 := by
  have := h.addC x (-x)
  rw [h.odd, h.even, show x + -x = 0 by grind, h.one] at this
  grind

theorem square_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem unit_bound {x : K} (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · apply Classical.byContradiction
    intro c
    have := mul_pos (show 0 < -1 - x by grind) (show 0 < 1 - x by grind)
    grind
  · apply Classical.byContradiction
    intro c
    have := mul_pos (show 0 < x - 1 by grind) (show 0 < 1 + x by grind)
    grind

theorem sincRatio_half {x : K} (l : 0 ≤ x) (u : x ≤ 1) {j : Nat} (hj : 0 < j) : -(1 / 2) ≤ sincRatio x j ∧ sincRatio x j ≤ 1 / 2 := by
  have c := le_cast (K := K) (show (2 : Int) ≤ (sinTerm j : Int) by
    unfold sinTerm
    have : 2 * j * 1 ≤ 2 * j * (2 * j + 1) := Nat.mul_le_mul_left _ (by omega)
    omega)
  rw [show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c
  have q := square_nonneg x
  have q1 : x * x ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left u l
    grind
  unfold sincRatio
  generalize ((sinTerm j : Int) : K) = J at *
  have p : 0 < J := by grind
  have e : -(x * x) = -(x * x) / J * J := by rw [Field.div_mul_cancel]; grind
  constructor <;> apply le_of_mul p <;> rw [← e] <;> grind

theorem sinc_near (h : IsTrig sn cs) {x : K} (l : 0 < x) (u : x ≤ 1) {n : Nat} {t : K}
    (tl : -t ≤ prod (sincRatio x) 0 n) (tu : prod (sincRatio x) 0 n ≤ t) :
    -t ≤ sn x / x - (1 + sum (sincRatio x) 0 n) ∧ sn x / x - (1 + sum (sincRatio x) 0 n) ≤ t := by
  have near : ∀ ε, 0 < ε → -(t + ε) ≤ sn x / x - (1 + sum (sincRatio x) 0 n) ∧ sn x / x - (1 + sum (sincRatio x) 0 n) ≤ t + ε := by
    intro ε pe
    obtain ⟨n0, hl⟩ := h.lim x l u (ε * x) (mul_pos pe l)
    have a := hl (n + n0) (by omega)
    have e : sn x = sn x / x * x := by rw [Field.div_mul_cancel]; grind
    have b : -ε ≤ sn x / x - (1 + sum (sincRatio x) 0 (n + n0)) ∧ sn x / x - (1 + sum (sincRatio x) 0 (n + n0)) ≤ ε := by
      generalize sn x / x = T at *
      constructor <;> apply le_of_mul l <;> grind
    rw [sum_add] at b
    have o := sum_le_one (q := sincRatio x) n0 (a := 0 + n) fun j hj => sincRatio_half (Std.le_of_lt l) u (by omega)
    have m := mul_bound tl tu o.1 o.2
    constructor <;> grind
  generalize sn x / x - (1 + sum (sincRatio x) 0 n) = d at *
  constructor
  · apply Classical.byContradiction
    intro c
    have := (near ((-t - d) / 2) (by grind)).1
    grind
  · apply Classical.byContradiction
    intro c
    have := (near ((d - t) / 2) (by grind)).2
    grind

theorem sin_small (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 1) : 0 ≤ sn y ∧ sn y ≤ y := by
  rcases (show y = 0 ∨ 0 < y by grind) with z | p
  · rw [z, sin_zero h]; grind
  have r1 : (((sinTerm (0 + 0 + 1) : Nat) : Int) : K) = 6 := Ring.intCast_ofNat 6
  have r2 : (((sinTerm (0 + 1 + 1) : Nat) : Int) : K) = 20 := Ring.intCast_ofNat 20
  have e1 : prod (sincRatio y) 0 2 = y ^ 4 / 120 := by simp only [prod, sincRatio]; rw [r1, r2]; grind
  have e2 : sum (sincRatio y) 0 2 = -(y * y) / 6 + y ^ 4 / 120 := by simp only [sum, prod, sincRatio]; rw [r1, r2]; grind
  have q := square_nonneg y
  have q1 : y * y ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left u l
    grind
  have q2 := OrderedRing.mul_le_mul_of_nonneg_left q1 q
  have q3 := OrderedRing.mul_nonneg q q
  have s := sinc_near h p u (n := 2) (t := y ^ 4 / 120) (by rw [e1]; grind) (by rw [e1]; grind)
  rw [e2] at s
  have e : sn y = sn y / y * y := by rw [Field.div_mul_cancel]; grind
  generalize sn y / y = T at *
  have a := OrderedRing.mul_nonneg (show 0 ≤ T by grind) l
  have b := OrderedRing.mul_nonneg (show 0 ≤ 1 - T by grind) l
  constructor <;> grind

theorem near_angle (h : IsTrig sn cs) {x y t : K} (l : -t ≤ y - x) (u : y - x ≤ t) (t1 : t ≤ 1) :
    (-t ≤ sn y - sn x ∧ sn y - sn x ≤ t) ∧ (-t ≤ cs y - cs x ∧ cs y - cs x ≤ t) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (x + y) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (y - x) / 2 := ⟨_, rfl⟩
  have ex : x = m + -d := by grind
  have ey : y = m + d := by grind
  have s : -(t / 2) ≤ sn d ∧ sn d ≤ t / 2 := by
    rcases Std.le_total (a := 0) (b := d) with c | c
    · have := sin_small h c (by grind); constructor <;> grind
    · have := sin_small h (y := -d) (by grind) (by grind)
      rw [h.odd] at this
      constructor <;> grind
  have sq := squares h m
  have a := unit_bound (x := cs m) (by have := square_nonneg (sn m); grind)
  have b := unit_bound (x := sn m) (by have := square_nonneg (cs m); grind)
  have e1 : sn y - sn x = 2 * (cs m * sn d) := by rw [ex, ey, h.addS, h.addS, h.odd, h.even]; grind
  have e2 : cs y - cs x = -(2 * (sn m * sn d)) := by rw [ex, ey, h.addC, h.addC, h.odd, h.even]; grind
  have m1 := mul_bound a.1 a.2 s.1 s.2
  have m2 := mul_bound b.1 b.2 s.1 s.2
  rw [e1, e2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

/-- The cosine of a piece is the positive root. -/
theorem cos_nonneg (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 1) : 0 ≤ cs y := by
  have s := sin_small h (y := y / 2) (by grind) (by grind)
  have a := h.addC (y / 2) (y / 2)
  rw [show y / 2 + y / 2 = y by grind] at a
  have b := squares h (y / 2)
  have := mul_bound (a := sn (y / 2)) (b := sn (y / 2)) (A := 1 / 2) (B := 1 / 2) (by grind) (by grind) (by grind) (by grind)
  grind

/-! ### The balls -/

theorem len_square (h : Nat) (p : 0 < h) : len (h * h) ≤ 2 * len h := by
  have a := lt_len h
  have l0 := len_nonneg h
  have b := len_le (show 0 < h * h from Nat.mul_pos p p)
  have : h * h < 2 ^ (len h).toNat * 2 ^ (len h).toNat := Nat.mul_lt_mul'' a a
  rw [← Nat.pow_add] at this
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt b.1 this)
  omega

theorem sinTerm_pos : ∀ j, 0 < j → 0 < sinTerm j := fun j hj => Nat.mul_pos (by omega) (by omega)

theorem sinPiece_sound (t : IsTrig sn cs) {h b : Nat} (h0 : 0 < h) (hq : 1 ≤ (b : Int) - len h) {w q : Int} {p : Ball × Ball}
    (r : sinPiece h b w q = .ok p) :
    Holds (sn (((h : Int) : K) * 2 ^ (-(b : Int)))) p.1 ∧ Holds (cs (((h : Int) : K) * 2 ^ (-(b : Int)))) p.2 := by
  unfold sinPiece at r
  replace ⟨s, hs, r⟩ := bind_ok r
  replace ⟨x, hx, r⟩ := bind_ok r
  replace ⟨x2, hx2, r⟩ := bind_ok r
  replace ⟨d, hd, r⟩ := bind_ok r
  replace ⟨z, hz, r⟩ := bind_ok r
  cases r
  obtain ⟨n1, nw⟩ := terms_spec (w := w) sinTerm_pos (show 1 ≤ 2 * ((b : Int) - len h) by omega) 1 (by omega) 0 rfl (by omega)
  generalize terms sinTerm (2 * (b - len h)) w 1 0 = n at *
  have ls := len_square h h0
  have na : (-(h * h : Int)).natAbs = h * h := by rw [Int.natAbs_neg, ← Int.natCast_mul, Int.natAbs_natCast]
  have pr := prod_le (K := K) sinTerm_pos (-(h * h : Int)) (2 * b) n
  rw [na] at pr
  have mn : 2 * ((b : Int) - len h) * n ≤ (((2 * b : Nat) : Int) - len (h * h)) * n :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have mm := zpow_mono (K := K) (show -((((2 * b : Nat) : Int) - len (h * h)) * n + lens sinTerm n) ≤ -w by omega)
  -- the number of the piece
  have x0 : 0 < ((h : Int) : K) * 2 ^ (-(b : Int)) := by
    have := lt_cast (K := K) (show (0 : Int) < h by omega)
    rw [Ring.intCast_zero] at this
    exact mul_pos this (zpow_pos _)
  have x1 : ((h : Int) : K) * 2 ^ (-(b : Int)) ≤ 1 := by
    have l := lt_len h
    have l0 := len_nonneg h
    have l := le_cast (K := K) (show (h : Int) ≤ 2 ^ (len h).toNat by exact_mod_cast Nat.le_of_lt l)
    rw [cast_pow, ← Field.zpow_natCast] at l
    have := OrderedRing.mul_le_mul_of_nonneg_right l (Std.le_of_lt (zpow_pos (K := K) (-(b : Int))))
    rw [← Field.zpow_add two_ne] at this
    have := zpow_mono (K := K) (show ((len h).toNat : Int) + -(b : Int) ≤ 0 by omega)
    rw [Field.zpow_zero] at this
    grind
  have er : ratio (K := K) sinTerm (-(h * h : Int)) (2 * b) = sincRatio (((h : Int) : K) * 2 ^ (-(b : Int))) := by
    funext j
    unfold ratio sincRatio
    rw [Field.zpow_neg_natCast, ← Field.div_div_left, Ring.intCast_neg, Ring.intCast_mul, show 2 * b = b + b by omega, Semiring.pow_add,
      Field.div_eq_mul_inv _ ((2 : K) ^ b * 2 ^ b), Field.inv_mul]
    congr 1
    grind
  have hp : Holds (((h : Int) : K) * 2 ^ (-(b : Int))) { m := h, r := 0, e := -(b : Int) } := by
    unfold Holds
    simp only [Int.natCast_zero, Int.sub_zero, Int.add_zero]
    exact ⟨Std.IsPreorder.le_refl _, Std.IsPreorder.le_refl _⟩
  rw [er] at pr
  generalize ((h : Int) : K) * 2 ^ (-(b : Int)) = y at *
  have sc := sinc_near t x0 x1 (n := n) (t := 2 ^ (-w)) (by grind) (by grind)
  rw [← er] at sc
  have hs := series_sound sinTerm_pos n1 sc.1 sc.2 hs
  have hx := mul_sound hp hs hx
  rw [show y * (sn y / y) = sn y by grind] at hx
  have hd := sub_sound (lit_sound 1) (mul_sound hx hx hx2) hd
  rw [Ring.intCast_one] at hd
  have sq := squares t y
  exact ⟨hx, sqrt_sound hd ⟨cos_nonneg t (Std.le_of_lt x0) x1, .inl (by grind)⟩ hz⟩

theorem turn_sound (t : IsTrig sn cs) {x y : K} {s c a z : Ball} {q : Int} (hs : Holds (sn x) s) (hc : Holds (cs x) c)
    (ha : Holds (sn y) a) (hz : Holds (cs y) z) {p : Ball × Ball} (r : turn s c a z q = .ok p) :
    Holds (sn (x + y)) p.1 ∧ Holds (cs (x + y)) p.2 := by
  unfold turn at r
  replace ⟨b1, h1, r⟩ := bind_ok r
  replace ⟨b2, h2, r⟩ := bind_ok r
  replace ⟨b3, h3, r⟩ := bind_ok r
  replace ⟨b4, h4, r⟩ := bind_ok r
  replace ⟨b5, h5, r⟩ := bind_ok r
  replace ⟨b6, h6, r⟩ := bind_ok r
  cases r
  rw [t.addS, t.addC]
  exact ⟨add_sound (mul_sound hs hz h1) (mul_sound hc ha h2) h3, sub_sound (mul_sound hc hz h4) (mul_sound hs ha h5) h6⟩

theorem sinPieces_sound (t : IsTrig sn cs) {v : Nat} {q : Int} (y a : Nat) (ha : 1 ≤ a) (hy : y * 2 ^ a < 2 ^ v) {x : K} {s c : Ball}
    (hs : Holds (sn x) s) (hc : Holds (cs x) c) {p : Ball × Ball} (r : sinPieces y a v q s c = .ok p) :
    Holds (sn (x + ((y : Int) : K) * 2 ^ (-(v : Int)))) p.1 ∧ Holds (cs (x + ((y : Int) : K) * 2 ^ (-(v : Int)))) p.2 := by
  unfold sinPieces at r
  by_cases y0 : y = 0
  · rw [ite_eq_left y0] at r
    cases r
    subst y0
    rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show x + 0 * 2 ^ (-(v : Int)) = x by grind]
    exact ⟨hs, hc⟩
  rw [ite_eq_right y0] at r
  dsimp only at r
  have aw : a < v := by
    have : 1 * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  have hab : a < Min.min v (Max.max (a + 8) (3 * a)) := by omega
  have hbw : Min.min v (Max.max (a + 8) (3 * a)) ≤ v := by omega
  generalize Min.min v (Max.max (a + 8) (3 * a)) = b at *
  obtain ⟨z, hz, r⟩ := bind_ok r
  have dm := Nat.div_add_mod y (2 ^ (v - b))
  have ml := Nat.mod_lt y (Nat.two_pow_pos (v - b))
  rw [Nat.mul_comm] at dm
  generalize y / 2 ^ (v - b) = h at *
  have pw : 2 ^ v = 2 ^ (v - b) * 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  have hy' : (y - h * 2 ^ (v - b)) * 2 ^ b < 2 ^ v := by
    rw [pw]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)
  have hx : Holds (sn (x + ((h : Int) : K) * 2 ^ (-(b : Int)))) z.1 ∧ Holds (cs (x + ((h : Int) : K) * 2 ^ (-(b : Int)))) z.2 := by
    unfold sinStep at hz
    split at hz
    · next h0 =>
      cases hz
      subst h0
      rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show x + 0 * 2 ^ (-(b : Int)) = x by grind]
      exact ⟨hs, hc⟩
    · next h0 =>
      obtain ⟨k, hk, hz⟩ := bind_ok hz
      have q : 1 ≤ (b : Int) - len h := by
        have l := len_le (show 0 < h by omega)
        have : h * 2 ^ a < 2 ^ b := by
          have : h * 2 ^ (v - b) * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
          refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (v - b)) ?_
          rw [← pw, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (v - b)) h]
          omega
        have : 2 ^ ((len h - 1).toNat + a) < 2 ^ b := by
          rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l.1) this
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp this
        omega
      have k := sinPiece_sound t (by omega) q hk
      exact turn_sound t hs hc k.1 k.2 hz
  have ih := sinPieces_sound t (y - h * 2 ^ (v - b)) b (by omega) hy' hx.1 hx.2 r
  have e1 : (y : Int) = h * 2 ^ (v - b) + ((y - h * 2 ^ (v - b) : Nat) : Int) := by
    have : y = h * 2 ^ (v - b) + (y - h * 2 ^ (v - b)) := by omega
    exact_mod_cast this
  have e2 : (2 : K) ^ (-(b : Int)) = 2 ^ (v - b) * 2 ^ (-(v : Int)) := by
    rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; congr 1; omega
  rw [e1]
  generalize ((y - h * 2 ^ (v - b) : Nat) : Int) = y' at *
  rw [Ring.intCast_add, Ring.intCast_mul, cast_pow]
  rw [e2] at ih
  rwa [show x + (((h : Int) : K) * 2 ^ (v - b) + (y' : K)) * 2 ^ (-(v : Int)) =
    x + ((h : Int) : K) * (2 ^ (v - b) * 2 ^ (-(v : Int))) + (y' : K) * 2 ^ (-(v : Int)) by grind]
termination_by if y = 0 then 0 else v - a + 1
decreasing_by
  rw [ite_eq_right y0]
  split <;> omega

theorem doubled_sound (t : IsTrig sn cs) {q : Int} (k : Nat) {x : K} {s c : Ball} (hs : Holds (sn x) s) (hc : Holds (cs x) c)
    {p : Ball × Ball} (r : doubled k s c q = .ok p) : Holds (sn (x * 2 ^ k)) p.1 ∧ Holds (cs (x * 2 ^ k)) p.2 := by
  induction k generalizing x s c with
  | zero => cases r; rw [Semiring.pow_zero, show x * 1 = x by grind]; exact ⟨hs, hc⟩
  | succ k ih =>
    replace ⟨d, hd, r⟩ := bind_ok r
    replace ⟨s1, h1, r⟩ := bind_ok r
    replace ⟨b, hb, r⟩ := bind_ok r
    replace ⟨c1, h2, r⟩ := bind_ok r
    have hd := add_sound hs hs hd
    have h1 := mul_sound hd hc h1
    have h2 := sub_sound (lit_sound 1) (mul_sound hd hs hb) h2
    rw [Ring.intCast_one] at h2
    have sq := squares t x
    have := ih (x := x + x) (by rwa [t.addS, show sn x * cs x + cs x * sn x = (sn x + sn x) * cs x by grind])
      (by rwa [t.addC, show cs x * cs x - sn x * sn x = 1 - (sn x + sn x) * sn x by grind]) r
    rwa [show x * 2 ^ (k + 1) = (x + x) * 2 ^ k by rw [Semiring.pow_succ]; grind]

theorem shift_small {m a v : Nat} {k : Int} (h : len m + k + a ≤ v) : shift m k * 2 ^ a < 2 ^ v := by
  have l1 := lt_len m
  have l0 := len_nonneg m
  unfold shift
  split
  · next k0 =>
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right l1 (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · next k0 =>
    have : m / 2 ^ (-k).toNat * 2 ^ (-k).toNat ≤ m := Nat.div_mul_le_self _ _
    generalize m / 2 ^ (-k).toNat = d at *
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (-k).toNat) ?_
    have h1 : d * 2 ^ (-k).toNat * 2 ^ a < 2 ^ (len m).toNat * 2 ^ a := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at h1 ⊢
    rw [Nat.mul_right_comm]
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

/-- The middle of a ball is below 2^b in size. -/
theorem middle_lt (m e : Int) : -(2 ^ (len m.natAbs + e) : K) ≤ (m : K) * 2 ^ e ∧ (m : K) * 2 ^ e ≤ 2 ^ (len m.natAbs + e) := by
  have l := lt_len m.natAbs
  have l0 := len_nonneg m.natAbs
  have na := natAbs_bounds (K := K) m
  have l := le_cast (K := K) (show (m.natAbs : Int) ≤ 2 ^ (len m.natAbs).toNat by exact_mod_cast Nat.le_of_lt l)
  rw [cast_pow, ← Field.zpow_natCast, show (((len m.natAbs).toNat : Int)) = len m.natAbs by omega] at l
  rw [Field.zpow_add two_ne]
  have pw := Std.le_of_lt (zpow_pos (K := K) e)
  have a := OrderedRing.mul_le_mul_of_nonneg_right (show (m : K) ≤ 2 ^ len m.natAbs by grind) pw
  have b := OrderedRing.mul_le_mul_of_nonneg_right (show -(2 ^ len m.natAbs : K) ≤ m by grind) pw
  constructor <;> grind

theorem small_powers {b p : Int} (h : 2 * b ≤ -p - 8) :
    (2 ^ b * (2 ^ b * 2 ^ b) : K) ≤ 2 ^ (b - p - 8) ∧ (2 ^ b * 2 ^ b : K) ≤ 2 ^ (-p - 8) := by
  rw [← Field.zpow_add two_ne, ← Field.zpow_add two_ne]
  exact ⟨zpow_mono (by omega), zpow_mono (by omega)⟩

/-- y (1 - y^2 / 3) <= sin y. -/
theorem sin_least (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 1) : y - y * (y * y) / 3 ≤ sn y := by
  rcases (show y = 0 ∨ 0 < y by grind) with z | p
  · rw [z, sin_zero h]; grind
  have r1 : (((sinTerm (0 + 0 + 1) : Nat) : Int) : K) = 6 := Ring.intCast_ofNat 6
  have e1 : prod (sincRatio y) 0 1 = -(y * y) / 6 := by simp only [prod, sincRatio]; rw [r1]; grind
  have e2 : sum (sincRatio y) 0 1 = -(y * y) / 6 := by simp only [sum, prod, sincRatio]; rw [r1]; grind
  have q := square_nonneg y
  have s := (sinc_near h p u (n := 1) (t := y * y / 6) (by rw [e1]; grind) (by rw [e1]; grind)).1
  rw [e2] at s
  have e : sn y = sn y / y * y := by rw [Field.div_mul_cancel]; grind
  generalize sn y / y = T at *
  have := OrderedRing.mul_nonneg (show 0 ≤ T - (1 - y * y / 3) by grind) l
  grind

/-- For a small angle, y and 1 will do. -/
theorem small_angle (t : IsTrig sn cs) {y d : K} (l : -d ≤ y) (u : y ≤ d) (d1 : d ≤ 1) :
    (-(d * (d * d)) ≤ sn y - y ∧ sn y - y ≤ d * (d * d)) ∧ (-(d * d) ≤ cs y - 1 ∧ cs y - 1 ≤ d * d) := by
  have pos : ∀ z : K, 0 ≤ z → z ≤ d → (-(d * (d * d)) ≤ sn z - z ∧ sn z - z ≤ d * (d * d)) ∧ (-(d * d) ≤ cs z - 1 ∧ cs z - 1 ≤ d * d) := by
    intro z z0 zd
    have a := sin_small t z0 (by grind)
    have b := sin_least t z0 (by grind)
    have c := sin_small t (y := z / 2) (by grind) (by grind)
    have q := (mul_bound (a := z) (b := z) (A := d) (B := d) (by grind) zd (by grind) zd).2
    have q0 := OrderedRing.mul_nonneg z0 z0
    have k := (mul_bound (a := z) (b := z * z) (A := d) (B := d * d) (by grind) zd (by grind) q).2
    have k0 := OrderedRing.mul_nonneg z0 q0
    have s := (mul_bound (a := sn (z / 2)) (b := sn (z / 2)) (A := z / 2) (B := z / 2) (by grind) c.2 (by grind) c.2).2
    have s0 := OrderedRing.mul_nonneg c.1 c.1
    have e := t.addC (z / 2) (z / 2)
    have f := squares t (z / 2)
    rw [show z / 2 + z / 2 = z by grind] at e
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
  rcases Std.le_total (a := 0) (b := y) with c | c
  · exact pos y c u
  · have := pos (-y) (by grind) (by grind)
    rw [t.odd, t.even] at this
    refine ⟨⟨?_, ?_⟩, this.2⟩ <;> grind

theorem trigMiddle_sound (t : IsTrig sn cs) {x : Ball} {p : Int} (hp : 0 < p) {r : Ball × Ball} (h : trigMiddle x p = .ok r) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) r.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) r.2 := by
  have zero : Holds (sn 0) (lit 0) := by rw [sin_zero t, ← Ring.intCast_zero (α := K)]; exact lit_sound 0
  have one : Holds (cs 0) (lit 1) := by rw [t.one, ← intCast_one]; exact lit_sound 1
  unfold trigMiddle at h
  split at h
  · next m0 =>
    cases h
    rw [m0, Ring.intCast_zero, show (0 : K) * 2 ^ x.e = 0 by grind]
    exact ⟨zero, one⟩
  next m0 =>
  split at h
  · next small =>
    replace ⟨s, hs, h⟩ := bind_ok h
    replace ⟨c, hc, h⟩ := bind_ok h
    cases h
    have b := middle_lt (K := K) x.m x.e
    have b1 := zpow_mono (K := K) (show len x.m.natAbs + x.e ≤ 0 by omega)
    rw [Field.zpow_zero] at b1
    have d := small_angle t b.1 b.2 b1
    have w := small_powers (K := K) small
    have hs := add_sound (point (n := x.m) (e := x.e)) (unit_ball (Std.le_trans (by grind) d.1.1) (Std.le_trans d.1.2 w.1)) hs
    have hc := add_sound (lit_sound 1) (unit_ball (Std.le_trans (by grind) d.2.1) (Std.le_trans d.2.2 w.2)) hc
    rw [Ring.intCast_one] at hc
    rw [show ∀ a b : K, a + (b - a) = b by grind] at hs hc
    exact ⟨hs, hc⟩
  dsimp only at h
  have l3 := len_nonneg p.toNat
  generalize hk : Max.max 0 (len x.m.natAbs + x.e + 8) = k at *
  have k0 : 0 ≤ k := by omega
  generalize hv : p + 2 * k + 2 * len p.toNat + 8 + (k - (len x.m.natAbs + x.e)) = v at *
  have v0 : 0 < v := by omega
  replace ⟨y, hy, h⟩ := bind_ok h
  replace ⟨s, hs, h⟩ := bind_ok h
  replace ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨n, rfl⟩ : ∃ n : Nat, v = n := ⟨v.toNat, by omega⟩
  rw [Int.toNat_natCast] at hy
  have near := shift_near (K := K) x.m.natAbs (x.e - k + n)
  have a := sinPieces_sound t _ _ (by omega) (shift_small (by omega)) zero one hy
  generalize shift x.m.natAbs (x.e - k + n) = Y at *
  -- the angle, without its sign, and what was cut off
  have pn := zpow_pos (K := K) (-(n : Int))
  have e1 : (2 : K) ^ x.e = 2 ^ (x.e - k + n) * 2 ^ (-(n : Int)) * 2 ^ k.toNat := by
    rw [← Field.zpow_natCast 2 k.toNat, ← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
  have cl := OrderedRing.mul_le_mul_of_nonneg_right near.1 (Std.le_of_lt pn)
  have cu := OrderedRing.mul_le_mul_of_nonneg_right near.2 (Std.le_of_lt pn)
  have n1 := zpow_mono (K := K) (show -(n : Int) ≤ 0 by omega)
  rw [Field.zpow_zero] at n1
  have d := near_angle t (x := 0 + ((Y : Int) : K) * 2 ^ (-(n : Int))) (y := ((x.m.natAbs : Int) : K) * 2 ^ (x.e - k + n) * 2 ^ (-(n : Int)))
    (t := 2 ^ (-(n : Int))) (by grind) (by grind) n1
  have hs := add_sound a.1 (unit_ball d.1.1 d.1.2) hs
  have hc := add_sound a.2 (unit_ball d.2.1 d.2.2) hc
  generalize hz : ((x.m.natAbs : Int) : K) * 2 ^ (x.e - k + n) * 2 ^ (-(n : Int)) = z at *
  rw [show ∀ a b : K, a + (b - a) = b by grind] at hs hc
  split at h
  · next neg =>
    have b := doubled_sound t k.toNat (x := -z) (by rw [t.odd]; exact neg_sound hs) (by rw [t.even]; exact hc) h
    have : (x.m : K) = -((x.m.natAbs : Int) : K) := by rw [← Ring.intCast_neg]; congr 1; omega
    rwa [show (x.m : K) * 2 ^ x.e = -z * 2 ^ k.toNat by rw [this, e1, ← hz]; grind]
  · next pos =>
    have b := doubled_sound t k.toNat hs hc h
    have : (x.m : K) = ((x.m.natAbs : Int) : K) := by congr 1; omega
    rwa [show (x.m : K) * 2 ^ x.e = z * 2 ^ k.toNat by rw [this, e1, ← hz]; grind]

theorem sinCos_sound (t : IsTrig sn cs) {x : K} {a : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) {c : Ball × Ball}
    (r : sinCos a p = .ok c) : Holds (sn x) c.1 ∧ Holds (cs x) c.2 := by
  unfold sinCos at r
  split at r
  · cases r
  next r1 =>
  obtain ⟨z, hz, r⟩ := bind_ok r
  have m := trigMiddle_sound t hp hz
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
  have d := near_angle t (x := (a.m : K) * 2 ^ a.e) (y := x) (t := ((a.r : Int) : K) * 2 ^ a.e) (by grind) (by grind) t1
  split at r
  · next r0 =>
    cases r
    rw [r0, show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero] at hx
    rwa [show x = (a.m : K) * 2 ^ a.e by grind]
  · replace ⟨s, hs, r⟩ := bind_ok r
    replace ⟨k, hk, r⟩ := bind_ok r
    cases r
    have hs := add_sound m.1 (holds_zero d.1.1 d.1.2) hs
    have hk := add_sound m.2 (holds_zero d.2.1 d.2.2) hk
    rw [show ∀ a b : K, a + (b - a) = b by grind] at hs hk
    exact ⟨hs, hk⟩

/-- **The ball of `sin` holds sin x**, for each x in the ball it was given. -/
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
