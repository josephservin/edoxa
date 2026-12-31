/-
`arctan` of `precise` (lib/precise_reals.edoxa: arctan, arctan_near, turned_on, arctan_guess, arctan_formula).

From some y near arctan m, the library turns the point (1, m) back by y. The new point is (d, e) with d = cos y + m sin y and e = m cos y - sin y,
and arctan m is y + u with u = e / d, wrong by at most |u|^3. Nothing is assumed of y, which comes from the same function with a third of the bits, or
from a formula; that no full turn is lost is tested.

* `below_tangent`   y cos y <= sin y for 0 <= y <= 2
* `turned_away`     cos y <= 0 for 2 <= y <= 23/5
* `arctan_step`     if |v| <= 23/5, cos v > 0 and sin v = u cos v, then |v - u| <= |u|^3
* `arctan_near`     arctan x and arctan y are no farther from each other than x and y
* `arctanLong_sound` **if x is in the ball a, and `arctanLong` of a gives a ball, then arctan x is in it**

Assumed: sine and cosine as in Trig.lean (`IsTrig`), and a function at with sin (at x) = x cos (at x), cos (at x) > 0 and |at x| <= 8/5 (`IsArctan`).
The arc tangent of the real numbers is such a function, as pi / 2 < 8/5; no derivative and no pi is needed.
-/
import EdoxaProofs.Log
import EdoxaProofs.QuickTrig256
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- `arctan_formula`: x / (1 + 7/25 x^2). -/
def arctanFormula (x : Ball) (q : Int) : Result Ball := do
  let c ← div (lit 7) (lit 25) q
  div x (← add (lit 1) (← mul (← mul c x q) x q) q) q

/-- `arctan_guess`. -/
def arctanGuess (x : Ball) (q : Int) : Result Ball :=
  if len x.m.natAbs + x.e ≤ 0 then arctanFormula x q
  else do
    let h ← div (lit (if 0 < x.m then 11 else -11)) (lit 7) q
    sub h (← arctanFormula (← div (lit 1) x q) q) q

/-- `turned_on`: y + u + a ball around 0 for |u|^3, where u = n / d. -/
def turnedOn (y n d : Ball) (q : Int) : Result Ball := do
  let u ← div n d q
  let h ← cubeOf u q
  add (← add y u q) h q

/-- One step from y towards arctan x. -/
def arctanStep (x y : Ball) (q : Int) : Result Ball := do
  let t ← sinCos y q
  let d ← add t.2 (← mul x t.1 q) q
  if (← below (abs y) (lit 3) q) && (← below (lit 0) d q) then
    turnedOn y (← sub (← mul x t.2 q) t.1 q) d q
  else .error .tooFew

/-- `arctan_near`, where q is the precision. -/
def arctanNear (x : Ball) (w : Nat) (q : Int) : Result Ball :=
  if w < 20 then do
    let b ← arctanGuess x q
    arctanStep x { b with r := 0 } q
  else do
    let b ← arctanNear x (w / 3 + 2) ((w / 3 : Nat) + 12)
    arctanStep x { b with r := 0 } q
termination_by w

/-- The arc tangent of the middle. -/
def arctanMiddle (x : Ball) (p : Int) : Result Ball :=
  if x.m = 0 then .ok (lit 0)
  else if 2 * (len x.m.natAbs + x.e) ≤ -p - 8 then add { x with r := 0 } { m := 0, r := 1, e := len x.m.natAbs + x.e - p - 8 } p
  else arctanNear { x with r := 0 } (p + 2 * len p.toNat + 8).toNat (p + 2 * len p.toNat + 8)

/-- From the arc tangent z of the middle to all of the ball x. -/
def arctanRest (x z : Ball) (p : Int) : Result Ball :=
  if x.r = 0 then add z (lit 0) p else add z { m := 0, r := x.r, e := x.e } p

/-- `arctan` for any number of bits. For few bits QuickArctan.lean has another way to the middle. -/
def arctanLong (x : Ball) (p : Int) : Result Ball :=
  if 0 < len x.r + x.e then .error .tooFew
  else do
    let z ← arctanMiddle x p
    arctanRest x z p

/-! ### The arc tangent -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

variable {sn cs : K → K}

/-- What is assumed of the arc tangent. -/
structure IsArctan (sn cs at' : K → K) : Prop where
  tan : ∀ x, sn (at' x) = x * cs (at' x)
  pos : ∀ x, 0 < cs (at' x)
  low : ∀ x, -(8 / 5) ≤ at' x
  high : ∀ x, at' x ≤ 8 / 5

theorem double (h : IsTrig sn cs) (y : K) : sn y = 2 * (sn (y / 2) * cs (y / 2)) ∧ cs y = 1 - 2 * (sn (y / 2) * sn (y / 2)) := by
  have a := h.addS (y / 2) (y / 2)
  have b := h.addC (y / 2) (y / 2)
  have c := squares h (y / 2)
  rw [show y / 2 + y / 2 = y by grind] at a b
  constructor <;> grind

theorem below_tangent1 (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 1) : y * cs y ≤ sn y := by
  have a := sin_least h l u
  have b := sin_least h (y := y / 2) (by grind) (by grind)
  have c := (double h y).2
  have q := square_nonneg y
  have q1 : y * y ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left u l
    grind
  -- sin (y/2) >= 11/24 y, so cos y <= 1 - y^2/3
  have b1 : 11 / 24 * y ≤ sn (y / 2) := by
    have := OrderedRing.mul_nonneg l (show 0 ≤ 1 - y * y by grind)
    grind
  have b2 := OrderedRing.mul_nonneg (show 0 ≤ sn (y / 2) - 11 / 24 * y by grind) (show 0 ≤ sn (y / 2) + 11 / 24 * y by grind)
  have := OrderedRing.mul_nonneg l (show 0 ≤ 1 - y * y / 3 - cs y by grind)
  grind

theorem sin_nonneg (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 2) : 0 ≤ sn y := by
  have a := (sin_small h (y := y / 2) (by grind) (by grind)).1
  have b := cos_nonneg h (y := y / 2) (by grind) (by grind)
  have := OrderedRing.mul_nonneg a b
  have := (double h y).1
  grind

/-- y <= tan y, as long as the cosine is above 0. -/
theorem below_tangent (h : IsTrig sn cs) {y : K} (l : 0 ≤ y) (u : y ≤ 2) : y * cs y ≤ sn y := by
  have a := below_tangent1 h (y := y / 2) (by grind) (by grind)
  have b := cos_nonneg h (y := y / 2) (by grind) (by grind)
  have c := double h y
  have d := squares h (y / 2)
  have e := OrderedRing.mul_nonneg (show 0 ≤ sn (y / 2) - y / 2 * cs (y / 2) by grind) b
  have f := OrderedRing.mul_nonneg l (square_nonneg (sn (y / 2)))
  have g : y * (cs (y / 2) * cs (y / 2)) = y * (1 - sn (y / 2) * sn (y / 2)) := by rw [← d]; grind
  rw [c.1, c.2]
  grind

/-- One doubling, for the square of the sine. -/
theorem square_double (h : IsTrig sn cs) {y a b : K} (l : a ≤ sn (y / 2) * sn (y / 2)) (u : sn (y / 2) * sn (y / 2) ≤ b) {c : K}
    (ca : c ≤ 4 * a * (1 - a)) (cb : c ≤ 4 * b * (1 - b)) : c ≤ sn y * sn y := by
  have d := (double h y).1
  have e := squares h (y / 2)
  have f : sn y * sn y = 4 * (sn (y / 2) * sn (y / 2)) * (1 - sn (y / 2) * sn (y / 2)) := by grind
  rw [f]
  generalize sn (y / 2) * sn (y / 2) = q at *
  -- the parabola lies above its chord
  have g := OrderedRing.mul_nonneg (show 0 ≤ q - a by grind) (show 0 ≤ b - q by grind)
  rcases Std.le_total (a := a + b) (b := 1) with s | s
  · have := OrderedRing.mul_nonneg (show 0 ≤ q - a by grind) (show 0 ≤ 1 - (a + b) by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ b - q by grind) (show 0 ≤ a + b - 1 by grind)
    grind

theorem square_most (h : IsTrig sn cs) {y b : K} (u : sn (y / 2) * sn (y / 2) ≤ b) (hb : b ≤ 1 / 2) : sn y * sn y ≤ 4 * b * (1 - b) := by
  have d := (double h y).1
  have e := squares h (y / 2)
  have f : sn y * sn y = 4 * (sn (y / 2) * sn (y / 2)) * (1 - sn (y / 2) * sn (y / 2)) := by grind
  rw [f]
  generalize sn (y / 2) * sn (y / 2) = q at *
  have := OrderedRing.mul_nonneg (show 0 ≤ b - q by grind) (show 0 ≤ 1 - (b + q) by grind)
  grind

/-- Between 2 and 23/5 the cosine is not above 0: the angle is halved four times. -/
theorem turned_away (h : IsTrig sn cs) {y : K} (l : 2 ≤ y) (u : y ≤ 23 / 5) : cs y ≤ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v = y / 2 / 2 / 2 / 2 := ⟨_, rfl⟩
  have v1 : 1 / 8 ≤ v := by grind
  have v2 : v ≤ 23 / 80 := by grind
  have s := (sin_small h (y := v) (by grind) (by grind)).2
  have t : 3 / 25 ≤ sn v := by
    have a := sin_least h (y := v) (by grind) (by grind)
    have b := mul_bound (a := v) (b := v) (A := 23 / 80) (B := 23 / 80) (by grind) v2 (by grind) v2
    have := OrderedRing.mul_le_mul_of_nonneg_left b.2 (show 0 ≤ v by grind)
    grind
  have q1 := (mul_bound (a := sn v) (b := sn v) (A := 23 / 80) (B := 23 / 80) (by grind) (by grind) (by grind) (by grind)).2
  have q2 : 9 / 625 ≤ sn v * sn v := by
    have := OrderedRing.mul_nonneg (show 0 ≤ sn v - 3 / 25 by grind) (show 0 ≤ sn v + 3 / 25 by grind)
    grind
  rw [hv] at q1 q2
  have a1 := square_double h q2 q1 (c := 1 / 20) (by grind) (by grind)
  have b1 := square_most h q1 (by grind)
  have a2 := square_double h a1 (Std.le_trans b1 (show _ ≤ 38 / 125 by grind)) (c := 19 / 100) (by grind) (by grind)
  have b2 := square_most h (y := y / 2 / 2) (b := 38 / 125) (by grind) (by grind)
  have a3 := square_double h a2 (Std.le_trans b2 (show _ ≤ 847 / 1000 by grind)) (c := 1 / 2) (by grind) (by grind)
  have := (double h y).2
  grind

theorem arctan_step_pos (h : IsTrig sn cs) {v u : K} (l : 0 ≤ v) (r : v ≤ 23 / 5) (c : 0 < cs v) (e : sn v = u * cs v) :
    0 ≤ u ∧ v ≤ u ∧ u - v ≤ u * u * u := by
  have v2 : v ≤ 2 := by
    apply Classical.byContradiction
    intro n
    have := turned_away h (y := v) (by grind) r
    grind
  have a := below_tangent h l v2
  have vu : v ≤ u := le_of_mul c (by grind)
  have u0 : 0 ≤ u := by grind
  refine ⟨u0, vu, ?_⟩
  have sq := squares h v
  have c1 := (unit_bound (x := cs v) (by have := square_nonneg (sn v); grind)).2
  have s1 := (unit_bound (x := sn v) (by have := square_nonneg (cs v); grind)).2
  have sv : sn v ≤ v := by
    rcases Std.le_total (a := v) (b := 1) with w | w
    · exact (sin_small h l w).2
    · grind
  -- u - u^3 = u (1 - u^2) <= u cos v = sin v <= v, for cos v >= cos^2 v = 1 - u^2 cos^2 v >= 1 - u^2
  have uu := square_nonneg u
  have k1 : cs v * cs v ≤ cs v := by have := OrderedRing.mul_nonneg (show 0 ≤ cs v by grind) (show 0 ≤ 1 - cs v by grind); grind
  have k2 := OrderedRing.mul_nonneg uu (show 0 ≤ 1 - cs v * cs v by grind)
  have k4 : sn v * sn v = u * u * (cs v * cs v) := by rw [e]; grind
  have k3 : 1 - u * u ≤ cs v := by grind
  have := OrderedRing.mul_nonneg u0 (show 0 ≤ cs v - (1 - u * u) by grind)
  grind

theorem arctan_step (h : IsTrig sn cs) {v u : K} (l : -(23 / 5) ≤ v) (r : v ≤ 23 / 5) (c : 0 < cs v) (e : sn v = u * cs v)
    {t : K} (tl : -t ≤ u) (tu : u ≤ t) : -(t * t * t) ≤ v - u ∧ v - u ≤ t * t * t := by
  rcases Std.le_total (a := 0) (b := v) with p | p
  · have s := arctan_step_pos h p r c e
    have := cube_le s.1 tu
    constructor <;> grind
  · have s := arctan_step_pos h (v := -v) (u := -u) (by grind) (by grind) (by rw [h.even]; exact c) (by rw [h.even, h.odd]; grind)
    have := cube_le (u := -u) (t := t) s.1 (by grind)
    constructor <;> grind

/-- The cosine falls from 0 to 2. -/
theorem cos_falls (h : IsTrig sn cs) {x y : K} (l : 0 ≤ x) (m : x ≤ y) (u : y ≤ 2) : cs y ≤ cs x := by
  obtain ⟨a, ha⟩ : ∃ a, a = (x + y) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (y - x) / 2 := ⟨_, rfl⟩
  have e : cs x - cs y = 2 * (sn a * sn d) := by
    rw [show x = a + -d by grind, show y = a + d by grind, h.addC, h.addC, h.odd, h.even]; grind
  have := OrderedRing.mul_nonneg (sin_nonneg h (y := a) (by grind) (by grind)) (sin_nonneg h (y := d) (by grind) (by grind))
  grind

theorem arctan_up (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x y : K} (o : at' x ≤ at' y) : at' y - at' x ≤ y - x := by
  have x1 := ha.low x
  have x2 := ha.high x
  have y1 := ha.low y
  have y2 := ha.high y
  have cx := ha.pos x
  have cy := ha.pos y
  have tx := ha.tan x
  have ty := ha.tan y
  generalize at' x = a at *
  generalize at' y = b at *
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (b - a) / 2 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by grind
  -- cos d > 0, since d is no farther from 0 than a or b
  have cd : 0 < cs d := by
    rcases Std.le_total (a := d) (b := b) with c | c
    · have := cos_falls h d0 c (by grind); grind
    · have := cos_falls h d0 (show d ≤ -a by grind) (by grind)
      rw [h.even] at this
      grind
  have ea : a = m + -d := by grind
  have eb : b = m + d := by grind
  have p := mul_pos cx cy
  have sm := squares h m
  have sd := squares h d
  have e1 : cs a * cs b = cs d * cs d - sn m * sn m := by
    rw [ea, eb, h.addC, h.addC, h.odd, h.even]; grind
  have e2 : (y - x) * (cs a * cs b) = 2 * (sn d * cs d) := by
    have : (y - x) * (cs a * cs b) = sn b * cs a - cs b * sn a := by grind
    rw [this, ea, eb, h.addC, h.addC, h.addS, h.addS, h.odd, h.even]; grind
  have t := OrderedRing.mul_nonneg (show 0 ≤ sn d - d * cs d by have := below_tangent h d0 (by grind); grind) (Std.le_of_lt cd)
  have q := OrderedRing.mul_nonneg d0 (square_nonneg (sn m))
  rw [show b - a = 2 * d by grind]
  apply le_of_mul p
  rw [e2, e1]
  grind

/-- Arc tangents are no farther from each other than the numbers. -/
theorem arctan_near (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x y t : K} (l : -t ≤ y - x) (u : y - x ≤ t) :
    -t ≤ at' y - at' x ∧ at' y - at' x ≤ t := by
  rcases Std.le_total (a := at' x) (b := at' y) with c | c
  · have := arctan_up h ha c; constructor <;> grind
  · have := arctan_up h ha c; constructor <;> grind

theorem arctan_zero (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') : at' 0 = 0 := by
  have l := ha.low 0
  have u := ha.high 0
  have := arctan_step h (v := at' 0) (u := 0) (t := 0) (by grind) (by grind) (ha.pos 0) (ha.tan 0) (by grind) (by grind)
  grind

/-! ### The balls -/

theorem turnedOn_sound (h : IsTrig sn cs) {y v n d : K} {b bn bd c : Ball} {q : Int} (l : -(23 / 5) ≤ v) (g : v ≤ 23 / 5) (p : 0 < cs v)
    (t : sn v = n / d * cs v) (hy : Holds y b) (hn : Holds n bn) (hd : Holds d bd) (r : turnedOn b bn bd q = .ok c) : Holds (y + v) c := by
  unfold turnedOn at r
  replace ⟨u, hu, r⟩ := bind_ok r
  replace ⟨w, hw, r⟩ := bind_ok r
  replace ⟨s, hs, r⟩ := bind_ok r
  have hu := (div_sound hn hd hu).2
  generalize n / d = z at *
  obtain ⟨a, a1, a2, _, cu⟩ := cubeOf_sound hu hw
  have s3 := arctan_step h l g p t a1 a2
  have := add_sound (add_sound hy hu hs) (cu _ s3.1 s3.2) r
  rwa [show y + z + (v - z) = y + v by grind] at this

theorem arctanStep_sound (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x y : K} {a b c : Ball} {q : Int} (hq : 0 < q)
    (hx : Holds x a) (hy : Holds y b) (r : arctanStep a b q = .ok c) : Holds (at' x) c := by
  unfold arctanStep at r
  replace ⟨t, ht, r⟩ := bind_ok r
  replace ⟨xs, hxs, r⟩ := bind_ok r
  replace ⟨d, hd, r⟩ := bind_ok r
  replace ⟨b1, hb1, r⟩ := bind_ok r
  replace ⟨b2, hb2, r⟩ := bind_ok r
  split at r
  case isFalse => cases r
  next both =>
  simp only [Bool.and_eq_true] at both
  rw [both.1] at hb1
  rw [both.2] at hb2
  replace ⟨xc, hxc, r⟩ := bind_ok r
  replace ⟨n, hn, r⟩ := bind_ok r
  have ht := sinCos_sound h hq hy ht
  have hd := add_sound ht.2 (mul_sound hx ht.1 hxs) hd
  have hn := sub_sound (mul_sound hx ht.2 hxc) ht.1 hn
  have d0 := below_sound (lit_sound 0) hd hb2
  simp only [ite_true] at d0
  rw [Ring.intCast_zero] at d0
  have y3 : -3 < y ∧ y < 3 := by
    have three : ((3 : Int) : K) = 3 := Ring.intCast_ofNat 3
    rcases Std.le_total (a := 0) (b := y) with p | p
    · have := below_sound (abs_sound hy p (.inl rfl)) (lit_sound 3) hb1
      simp only [ite_true] at this
      constructor <;> grind
    · have := below_sound (abs_sound hy (y := -y) (by grind) (.inr rfl)) (lit_sound 3) hb1
      simp only [ite_true] at this
      constructor <;> grind
  have l := ha.low x
  have g := ha.high x
  have pc := ha.pos x
  have tn := ha.tan x
  -- turned back by y
  have e1 : cs (at' x + -y) = cs (at' x) * (cs y + x * sn y) := by rw [h.addC, h.odd, h.even, tn]; grind
  have e2 : sn (at' x + -y) = cs (at' x) * (x * cs y - sn y) := by rw [h.addS, h.odd, h.even, tn]; grind
  have cp : 0 < cs (at' x + -y) := by rw [e1]; exact mul_pos pc d0
  have tv : sn (at' x + -y) = (x * cs y - sn y) / (cs y + x * sn y) * cs (at' x + -y) := by rw [e1, e2]; grind
  have := turnedOn_sound h (by grind) (by grind) cp tv hy hn hd r
  rwa [show y + (at' x + -y) = at' x by grind] at this

theorem arctanNear_sound (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x : K} {a c : Ball} (w : Nat) {q : Int} (hq : 0 < q)
    (hx : Holds x a) (r : arctanNear a w q = .ok c) : Holds (at' x) c := by
  unfold arctanNear at r
  split at r <;>
  · obtain ⟨b, _, r⟩ := bind_ok r
    exact arctanStep_sound h ha hq hx (point (n := b.m) (e := b.e)) r

/-- From the middle to all of the ball. -/
theorem arctanRest_sound (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x : K} {a z c : Ball} {p : Int}
    (hx : Holds x a) (hz : Holds (at' ((a.m : K) * 2 ^ a.e)) z) (r : arctanRest a z p = .ok c) : Holds (at' x) c := by
  unfold Holds at hx
  rw [Ring.intCast_sub, Ring.intCast_add] at hx
  have d := arctan_near h ha (x := (a.m : K) * 2 ^ a.e) (y := x) (t := ((a.r : Int) : K) * 2 ^ a.e) (by grind) (by grind)
  unfold arctanRest at r
  split at r
  · next r0 =>
    rw [r0, show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero] at hx
    have := add_sound hz (lit_sound 0) r
    rwa [Ring.intCast_zero, ← show x = (a.m : K) * 2 ^ a.e by grind, show at' x + 0 = at' x by grind] at this
  · have := add_sound hz (holds_zero d.1 d.2) r
    rwa [show ∀ s t : K, s + (t - s) = t by grind] at this

theorem arctanLong_sound (h : IsTrig sn cs) {at' : K → K} (ha : IsArctan sn cs at') {x : K} {a c : Ball} {p : Int} (hp : 0 < p)
    (hx : Holds x a) (r : arctanLong a p = .ok c) : Holds (at' x) c := by
  unfold arctanLong at r
  split at r
  · cases r
  obtain ⟨z, hz, r⟩ := bind_ok r
  have hz : Holds (at' ((a.m : K) * 2 ^ a.e)) z := by
    unfold arctanMiddle at hz
    split at hz
    · next m0 =>
      cases hz
      rw [m0, Ring.intCast_zero, show (0 : K) * 2 ^ a.e = 0 by grind, arctan_zero h ha, ← Ring.intCast_zero (α := K)]
      exact lit_sound 0
    split at hz
    · next small =>
      have b := middle_lt (K := K) a.m a.e
      have w := (small_powers (K := K) small).1
      have l := ha.low ((a.m : K) * 2 ^ a.e)
      have g := ha.high ((a.m : K) * 2 ^ a.e)
      have s := arctan_step h (by grind) (by grind) (ha.pos _) (ha.tan _) b.1 b.2
      have := add_sound (point (n := a.m) (e := a.e)) (unit_ball (Std.le_trans (by grind) s.1) (Std.le_trans s.2 (by grind))) hz
      rwa [show ∀ a b : K, a + (b - a) = b by grind] at this
    · exact arctanNear_sound h ha _ (by have := len_nonneg p.toNat; omega) point hz
  exact arctanRest_sound h ha hx hz r

end
end Edoxa.Ball
