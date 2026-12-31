/-
`log` of `precise` (lib/precise_reals.edoxa: log, log_near).

From some y near log m, the library computes z = m / e^y and u = (z - 1) / (z + 1), and log m is y + 2u, wrong by at most |u|^3. Nothing is assumed of y,
which comes from the same function with a third of the bits, or from the length of m.

* `exp_ge`       1 + x <= e^x, so e grows and is positive
* `log_step`     if e^v = (1 + u) / (1 - u) and |u| <= 1/2, then |v - 2u| <= |u|^3
* `logLong_sound`   **if x is in the ball a, and `logLong` of a gives a ball, then x > 0 and log x is in it**

Assumed: a function e as for `exp` (`IsExp`), that each number is below some power of 2, and a function ln with e (ln x) = x for x > 0. The real numbers
have them.
-/
import EdoxaProofs.QuickExp256
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- log 2 * 2^100, about (`log_2`). -/
def log2 : Int := 878668439483319573618263538048

/-- `cube_of`: a ball around 0 for |u|^3, where |u| <= 1/2. -/
def cubeOf (u : Ball) (q : Int) : Result Ball := do
  let h ← round { m := 0, r := u.m.natAbs + u.r, e := u.e } q
  if -1 < len h.r + h.e then .error .tooFew
  else if h.e < -1152921504606846976 then .error .tooLarge
  else .ok { m := 0, r := h.r * h.r * h.r, e := 3 * h.e }

/-- u for z = x / e^y, and y + 2u + the ball for |u|^3. -/
def logStep (x y : Ball) (q : Int) : Result Ball := do
  let z ← mul x (← exp (neg y) q) q
  let u ← div (← sub z (lit 1) q) (← add z (lit 1) q) q
  let h ← cubeOf u q
  add (← add (← add y u q) u q) h q

/-- `log_near`, where q is the precision. -/
def logNear (x : Ball) (k : Int) (w : Nat) (q : Int) : Result Ball :=
  if w < 8 then logStep x { m := k * log2, r := 0, e := -100 } q
  else do
    let b ← logNear x k (w / 3 + 2) ((w / 3 : Nat) + len k.natAbs + 10)
    logStep x { b with r := 0 } q
termination_by w

/-- The logarithm of the middle, m > 0. -/
def logMiddle (m : Nat) (e p : Int) : Result Ball :=
  if len m + e = 1 ∧ m = shift 1 (len m - 1) then .ok (lit 0)
  else
    let b := len m
    let k := if m * 4 < 3 * 2 ^ b.toNat then b + e - 1 else b + e
    logNear { m := m, r := 0, e := e } k p.toNat (p + len k.natAbs + 8)

/-- From the logarithm z of the middle to all of the ball x. -/
def logRest (x z : Ball) (p : Int) : Result Ball :=
  if x.r = 0 then add z (lit 0) p
  else do add z (← div { m := 0, r := x.r, e := 0 } { m := x.m - x.r, r := 0, e := 0 } p) p

/-- `log` for any number of bits. A number that is not positive is an error, here `negative`. For few bits QuickLog.lean has another way to the middle. -/
def logLong (x : Ball) (p : Int) : Result Ball :=
  if x.m + x.r ≤ 0 then .error .negative
  else if x.m ≤ x.r then .error .tooFew
  else do
    let z ← logMiddle x.m.toNat x.e p
    logRest x z p

/-! ### The exponential function grows -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- No number is beyond all powers of 2. -/
def Archimedean (K : Type) [Field K] [LE K] : Prop := ∀ x : K, ∃ k : Nat, x ≤ 2 ^ k

/-- The first n terms, written out. -/
theorem prod2 (x : K) : prod (fun j => x / ((j : Int) : K)) 0 2 = x * x / 2 ∧ sum (fun j => x / ((j : Int) : K)) 0 2 = x + x * x / 2 := by
  have h1 : (((0 + 0 + 1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  have h2 : (((0 + 1 + 1 : Nat) : Int) : K) = 2 := Ring.intCast_ofNat 2
  simp only [sum, prod]; rw [h1, h2]; constructor <;> grind

theorem prod4 (x : K) : prod (fun j => x / ((j : Int) : K)) 0 4 = x ^ 4 / 24 ∧
    sum (fun j => x / ((j : Int) : K)) 0 4 = x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
  have h1 : (((0 + 0 + 1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  have h2 : (((0 + 1 + 1 : Nat) : Int) : K) = 2 := Ring.intCast_ofNat 2
  have h3 : (((0 + 2 + 1 : Nat) : Int) : K) = 3 := Ring.intCast_ofNat 3
  have h4 : (((0 + 3 + 1 : Nat) : Int) : K) = 4 := Ring.intCast_ofNat 4
  simp only [sum, prod]; rw [h1, h2, h3, h4]; constructor <;> grind

theorem sq_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem exp_neg {e : K → K} (he : IsExp e) (x : K) : e x * e (-x) = 1 := by
  rw [← he.add, show x + -x = 0 by grind, exp_zero he]

theorem exp_pos {e : K → K} (he : IsExp e) (x : K) : 0 < e x := by
  have h := sq_nonneg (e (x / 2))
  rw [← he.add, show x / 2 + x / 2 = x by grind] at h
  have := exp_neg he x
  apply Classical.byContradiction
  intro c
  have : e x = 0 := by grind
  grind

theorem exp_ge {e : K → K} (he : IsExp e) (ar : Archimedean K) (x : K) : 1 + x ≤ e x := by
  have small : ∀ y : K, -1 ≤ y → y ≤ 1 → 1 + y ≤ e y := by
    intro y l u
    have s := sq_nonneg y
    have p := prod2 y
    have := (series_near he l u (n := 2) (t := y * y / 2) (by omega) (by rw [p.1]; grind) (by rw [p.1]; grind)).1
    rw [p.2] at this
    grind
  have large : ∀ k : Nat, ∀ y : K, -1 ≤ y → y ≤ 2 ^ k → 1 + y ≤ e y := by
    intro k
    induction k with
    | zero => intro y l u; rw [Semiring.pow_zero] at u; exact small y l u
    | succ k ih =>
      intro y l u
      rw [Semiring.pow_succ] at u
      have h := ih (y / 2) (by grind) (by grind)
      have m := OrderedRing.mul_nonneg (show 0 ≤ e (y / 2) - (1 + y / 2) by grind) (show 0 ≤ e (y / 2) + (1 + y / 2) by grind)
      have s := sq_nonneg y
      have a := he.add (y / 2) (y / 2)
      rw [show y / 2 + y / 2 = y by grind] at a
      grind
  by_cases c : -1 ≤ x
  · obtain ⟨k, hk⟩ := ar x
    exact large k x c hk
  · have := exp_pos he x
    grind

theorem exp_grows {e : K → K} (he : IsExp e) (ar : Archimedean K) {x y : K} (h : x < y) : e x < e y := by
  have a := exp_ge he ar (y - x)
  have b := he.add x (y - x)
  rw [show x + (y - x) = y by grind] at b
  have := mul_pos (exp_pos he x) (show 0 < e (y - x) - 1 by grind)
  grind

/-! ### One step -/

theorem chain {A B P Q G : K} (p : A ≤ P) (q : Q ≤ B) (g : 0 ≤ G) (id : A - B = 2 * G) : Q ≤ P := by grind

/-- (1 + u) e^-s <= (1 - u) e^s for s = u + u^3/2, and the other way for s = u - u^3/2: so the area tangent of u lies between. -/
theorem tangent {e : K → K} (he : IsExp e) {u : K} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2) :
    (1 + u) * e (-(u + u ^ 3 / 2)) ≤ (1 - u) * e (u + u ^ 3 / 2) ∧ (1 - u) * e (u - u ^ 3 / 2) ≤ (1 + u) * e (-(u - u ^ 3 / 2)) := by
  have uu := OrderedRing.mul_nonneg u0 u0
  have u3 := OrderedRing.mul_nonneg uu u0
  have uq : u * u ≤ 1 / 4 := by
    have := mul_bound (a := u) (b := u) (A := 1 / 2) (B := 1 / 2) (by grind) u1 (by grind) u1
    grind
  have ud : u * u * u ≤ 1 / 4 * u := OrderedRing.mul_le_mul_of_nonneg_right uq u0
  have uc : u ^ 3 = u * u * u := by grind
  have ends : ∀ s : K, 0 ≤ s → s ≤ 1 →
      1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ e s ∧ e s ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 12 ∧
      1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ e (-s) ∧ e (-s) ≤ 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 12 := by
    intro s l r
    have q := sq_nonneg (s * s)
    have a := prod4 s
    have b := prod4 (-s)
    have a' := series_near he (x := s) (by grind) (by grind) (n := 4) (t := s ^ 4 / 24) (by omega) (by rw [a.1]; grind) (by rw [a.1]; grind)
    have b' := series_near he (x := -s) (by grind) (by grind) (n := 4) (t := s ^ 4 / 24) (by omega) (by rw [b.1]; grind) (by rw [b.1]; grind)
    rw [a.2] at a'
    rw [b.2] at b'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  constructor
  · obtain ⟨p, _, _, q⟩ := ends (u + u ^ 3 / 2) (by grind) (by grind)
    have p := OrderedRing.mul_le_mul_of_nonneg_left p (show 0 ≤ 1 - u by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left q (show 0 ≤ 1 + u by grind)
    -- s = u a
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + u * u / 2 := ⟨_, rfl⟩
    have a1 : 1 ≤ a := by grind
    have a2 : a ≤ 9 / 8 := by grind
    have hs : u + u ^ 3 / 2 = u * a := by grind
    rw [hs] at p q ⊢
    have b1 : a * a ≤ 81 / 64 := by
      have := mul_bound (a := a) (b := a) (A := 9 / 8) (B := 9 / 8) (by grind) a2 (by grind) a2
      grind
    have b0 := sq_nonneg a
    have c1 := OrderedRing.mul_le_mul_of_nonneg_left a1 b0
    have c2 := OrderedRing.mul_le_mul_of_nonneg_left b1 b0
    have c3 : u * (1 + u) * (a * a * (a * a)) ≤ 3 / 4 * (a * a * (a * a)) :=
      OrderedRing.mul_le_mul_of_nonneg_right (by grind) (sq_nonneg (a * a))
    have f : 0 ≤ 1 / 2 + a * a * a / 6 - a * a / 2 - u * (1 + u) * (a * a * (a * a)) / 24 := by grind
    have g := OrderedRing.mul_nonneg u3 f
    have id : (1 - u) * (1 + u * a + (u * a) ^ 2 / 2 + (u * a) ^ 3 / 6) - (1 + u) * (1 - u * a + (u * a) ^ 2 / 2 - (u * a) ^ 3 / 6 + (u * a) ^ 4 / 12)
        = 2 * (u * u * u * (1 / 2 + a * a * a / 6 - a * a / 2 - u * (1 + u) * (a * a * (a * a)) / 24)) := by grind
    exact chain p q g id
  · obtain ⟨_, p, q, _⟩ := ends (u - u ^ 3 / 2) (by grind) (by grind)
    have p := OrderedRing.mul_le_mul_of_nonneg_left p (show 0 ≤ 1 - u by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left q (show 0 ≤ 1 + u by grind)
    obtain ⟨a, ha⟩ : ∃ a, a = 1 - u * u / 2 := ⟨_, rfl⟩
    have a1 : 0 ≤ a := by grind
    have a2 : a ≤ 1 := by grind
    have hs : u - u ^ 3 / 2 = u * a := by grind
    rw [hs] at p q ⊢
    have b0 := sq_nonneg a
    have b1 : a * a ≤ 1 := by
      have := OrderedRing.mul_le_mul_of_nonneg_left a2 a1
      grind
    have c1 := OrderedRing.mul_le_mul_of_nonneg_left a2 b0
    have c2 := OrderedRing.mul_le_mul_of_nonneg_left b1 b0
    have c3 : u * (1 - u) * (a * a * (a * a)) ≤ 1 / 2 * (a * a * (a * a)) :=
      OrderedRing.mul_le_mul_of_nonneg_right (by grind) (sq_nonneg (a * a))
    have f : 0 ≤ 1 / 2 - a * a * a / 6 + a * a / 2 - u * (1 - u) * (a * a * (a * a)) / 24 := by grind
    have g := OrderedRing.mul_nonneg u3 f
    have id : (1 + u) * (1 - u * a + (u * a) ^ 2 / 2 - (u * a) ^ 3 / 6) - (1 - u) * (1 + u * a + (u * a) ^ 2 / 2 + (u * a) ^ 3 / 6 + (u * a) ^ 4 / 12)
        = 2 * (u * u * u * (1 / 2 - a * a * a / 6 + a * a / 2 - u * (1 - u) * (a * a * (a * a)) / 24)) := by grind
    exact chain q p g id

theorem log_step_pos {e : K → K} (he : IsExp e) (ar : Archimedean K) {u v : K} (l : 0 ≤ u) (r : u ≤ 1 / 2)
    (h : (1 - u) * e v = 1 + u) : -(u * u * u) ≤ v - (u + u) ∧ v - (u + u) ≤ u * u * u := by
  have t := tangent he l r
  have d := he.add (v / 2) (v / 2)
  rw [show v / 2 + v / 2 = v by grind] at d
  have n := exp_neg he (v / 2)
  have k : (1 - u) * e (v / 2) = (1 + u) * e (-(v / 2)) := by grind
  constructor
  · apply Classical.byContradiction
    intro c
    have g1 := exp_grows he ar (show v / 2 < u - u ^ 3 / 2 by grind)
    have g2 := exp_grows he ar (show -(u - u ^ 3 / 2) < -(v / 2) by grind)
    have m1 := mul_pos (show 0 < 1 - u by grind) (show 0 < e (u - u ^ 3 / 2) - e (v / 2) by grind)
    have m2 := mul_pos (show 0 < 1 + u by grind) (show 0 < e (-(v / 2)) - e (-(u - u ^ 3 / 2)) by grind)
    grind
  · apply Classical.byContradiction
    intro c
    have g1 := exp_grows he ar (show u + u ^ 3 / 2 < v / 2 by grind)
    have g2 := exp_grows he ar (show -(v / 2) < -(u + u ^ 3 / 2) by grind)
    have m1 := mul_pos (show 0 < 1 - u by grind) (show 0 < e (v / 2) - e (u + u ^ 3 / 2) by grind)
    have m2 := mul_pos (show 0 < 1 + u by grind) (show 0 < e (-(u + u ^ 3 / 2)) - e (-(v / 2)) by grind)
    grind

theorem cube_le {u t : K} (h : 0 ≤ u) (l : u ≤ t) : u * u * u ≤ t * t * t := by
  have a := mul_bound (a := u) (b := u) (A := t) (B := t) (by grind) l (by grind) l
  have b := mul_bound (a := u * u) (b := u) (A := t * t) (B := t) (by have := sq_nonneg u; grind) a.2 (by grind) l
  exact b.2

theorem log_step {e : K → K} (he : IsExp e) (ar : Archimedean K) {u v : K} (l : -(1 / 2) ≤ u) (r : u ≤ 1 / 2)
    (h : (1 - u) * e v = 1 + u) {t : K} (tl : -t ≤ u) (tu : u ≤ t) : -(t * t * t) ≤ v - (u + u) ∧ v - (u + u) ≤ t * t * t := by
  rcases Std.le_total (a := 0) (b := u) with c | c
  · have s := log_step_pos he ar c r h
    have := cube_le c tu
    constructor <;> grind
  · have n := exp_neg he v
    have s := log_step_pos he ar (u := -u) (v := -v) (by grind) (by grind) (by grind)
    have := cube_le (u := -u) (t := t) (by grind) (by grind)
    constructor <;> grind

/-! ### The balls -/

theorem round_middle {r : Nat} {e p : Int} {c : Ball} (h : round { m := 0, r := r, e := e } p = .ok c) : c.m = 0 := by
  have := check_ok h
  rw [← this]
  split <;> simp [cut, down]

/-- |w| is no more than the radius of the ball that `rounded zero (abs M + R) E` gives. -/
theorem radius_sound {w : K} {u h : Ball} {q : Int} (hu : Holds w u) (hh : round { m := 0, r := u.m.natAbs + u.r, e := u.e } q = .ok h) :
    -(((h.r : Int) : K) * 2 ^ h.e) ≤ w ∧ w ≤ ((h.r : Int) : K) * 2 ^ h.e := by
  have m0 := round_middle hh
  have pw := zpow_pos (K := K) u.e
  have big : Holds w { m := 0, r := u.m.natAbs + u.r, e := u.e } := by
    obtain ⟨v, rfl, v1, v2⟩ := holds_iff.mp hu
    have na := natAbs_bounds (K := K) u.m
    apply holds_zero <;> rw [Int.natCast_add, Ring.intCast_add]
    · have := OrderedRing.mul_le_mul_of_nonneg_right (show -(((u.m.natAbs : Int) : K) + ((u.r : Int) : K)) ≤ v by grind) (Std.le_of_lt pw)
      grind
    · exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) (Std.le_of_lt pw)
  have := round_sound big hh
  unfold Holds at this
  rw [m0, Int.zero_sub, Int.zero_add, Ring.intCast_neg] at this
  constructor <;> grind

theorem cube_ball (r : Nat) (e : Int) : ((r : Int) : K) * 2 ^ e * (((r : Int) : K) * 2 ^ e) * (((r : Int) : K) * 2 ^ e) =
    (((r * r * r : Nat) : Int) : K) * 2 ^ (3 * e) := by
  rw [show 3 * e = e + e + e by omega, Field.zpow_add two_ne, Field.zpow_add two_ne, Int.natCast_mul, Int.natCast_mul, Ring.intCast_mul, Ring.intCast_mul]
  grind

theorem cubeOf_sound {w : K} {u c : Ball} {q : Int} (hu : Holds w u) (r : cubeOf u q = .ok c) :
    ∃ t : K, -t ≤ w ∧ w ≤ t ∧ t ≤ 1 / 2 ∧ ∀ d, -(t * t * t) ≤ d → d ≤ t * t * t → Holds d c := by
  unfold cubeOf at r
  replace ⟨h, hh, r⟩ := bind_ok r
  have hw := radius_sound hu hh
  split at r
  · cases r
  next hs =>
  split at r
  · cases r
  cases r
  refine ⟨_, hw.1, hw.2, ?_, fun d l u => ?_⟩
  · have l := lt_len h.r
    have l0 := len_nonneg h.r
    have l := le_cast (K := K) (show (h.r : Int) ≤ 2 ^ (len h.r).toNat by exact_mod_cast Nat.le_of_lt l)
    rw [cast_pow, ← Field.zpow_natCast] at l
    have := OrderedRing.mul_le_mul_of_nonneg_right l (Std.le_of_lt (zpow_pos (K := K) h.e))
    rw [← Field.zpow_add two_ne] at this
    have := zpow_mono (K := K) (show ((len h.r).toNat : Int) + h.e ≤ -1 by omega)
    rw [Field.zpow_neg_one] at this
    grind
  · rw [cube_ball] at l u
    exact holds_zero l u

theorem logStep_sound {e : K → K} (he : IsExp e) (ar : Archimedean K) {l y : K} {x b c : Ball} {q : Int} (hq : 0 < q)
    (hx : Holds (e l) x) (hy : Holds y b) (r : logStep x b q = .ok c) : Holds l c := by
  unfold logStep at r
  replace ⟨x1, h1, r⟩ := bind_ok r
  replace ⟨z, hz, r⟩ := bind_ok r
  replace ⟨n, hn, r⟩ := bind_ok r
  replace ⟨d, hd, r⟩ := bind_ok r
  replace ⟨u, hu, r⟩ := bind_ok r
  replace ⟨h, hh, r⟩ := bind_ok r
  have hz := mul_sound hx (exp_sound he hq (neg_sound hy) h1) hz
  rw [← he.add] at hz
  have hn := sub_sound hz (lit_sound 1) hn
  have hd := add_sound hz (lit_sound 1) hd
  rw [Ring.intCast_one] at hn hd
  obtain ⟨d0, hu⟩ := div_sound hn hd hu
  have ev : (1 - (e (l + -y) - 1) / (e (l + -y) + 1)) * e (l + -y) = 1 + (e (l + -y) - 1) / (e (l + -y) + 1) := by grind
  generalize (e (l + -y) - 1) / (e (l + -y) + 1) = w at *
  replace ⟨a1, ha1, r⟩ := bind_ok r
  replace ⟨a2, ha2, r⟩ := bind_ok r
  obtain ⟨t, t1, t2, t3, cu⟩ := cubeOf_sound hu hh
  have s := log_step he ar (by grind) (by grind) ev t1 t2
  have := add_sound (add_sound (add_sound hy hu ha1) hu ha2) (cu _ s.1 s.2) r
  rwa [show y + w + w + (l + -y - (w + w)) = l by grind] at this

theorem logNear_sound {e : K → K} (he : IsExp e) (ar : Archimedean K) {l : K} {x c : Ball} {k : Int} (w : Nat) {q : Int} (hq : 0 < q)
    (hx : Holds (e l) x) (r : logNear x k w q = .ok c) : Holds l c := by
  unfold logNear at r
  split at r
  · exact logStep_sound he ar hq hx point r
  · obtain ⟨b, _, r⟩ := bind_ok r
    exact logStep_sound he ar hq hx (point (n := b.m) (e := b.e)) r

/-- What is assumed of the logarithm. -/
def IsLog (e ln : K → K) : Prop := ∀ x, 0 < x → e (ln x) = x

theorem ln_one {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) : ln 1 = 0 := by
  have h := hl 1 (by grind)
  have z := exp_zero he
  apply Classical.byContradiction
  intro n
  rcases (show ln 1 < 0 ∨ 0 < ln 1 by grind) with c | c
  · have := exp_grows he ar c; grind
  · have := exp_grows he ar c; grind

theorem logMiddle_sound {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {m : Nat} (hm : 0 < m) {f p : Int}
    (hp : 0 < p) {c : Ball} (r : logMiddle m f p = .ok c) : Holds (ln (((m : Int) : K) * 2 ^ f)) c := by
  have pos : 0 < ((m : Int) : K) * 2 ^ f := by
    have := lt_cast (K := K) (show (0 : Int) < m by omega)
    rw [Ring.intCast_zero] at this
    exact mul_pos this (zpow_pos f)
  unfold logMiddle at r
  split at r
  · next h =>
    cases r
    obtain ⟨h1, h⟩ := h
    have f0 : f ≤ 0 := by
      have := (len_le hm).2
      omega
    rw [show len m - 1 = -f by omega] at h
    unfold shift at h
    rw [ite_eq_left (by omega), Nat.one_mul] at h
    have : ((m : Int) : K) * 2 ^ f = 1 := by
      rw [h, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl, cast_pow, ← Field.zpow_natCast, ← Field.zpow_add two_ne,
        show ((-f).toNat : Int) + f = 0 by omega, Field.zpow_zero]
    rw [this, ln_one he ar hl, ← Ring.intCast_zero (α := K)]
    exact lit_sound 0
  · refine logNear_sound he ar _ ?_ ?_ r
    · have := len_nonneg (if m * 4 < 3 * 2 ^ (len m).toNat then len m + f - 1 else len m + f).natAbs
      omega
    · rw [hl _ pos]; exact point

/-- From the middle to all of the ball. -/
theorem logRest_sound {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {x : K} {a z c : Ball} {p : Int}
    (h1 : ¬ a.m ≤ a.r) (hx : Holds x a) (hz : Holds (ln ((a.m : K) * 2 ^ a.e)) z) (r : logRest a z p = .ok c) : 0 < x ∧ Holds (ln x) c := by
  obtain ⟨v, rfl, v1, v2⟩ := holds_iff.mp hx
  have mr := lt_cast (K := K) (show (0 : Int) < a.m - a.r by omega)
  rw [Ring.intCast_zero, Ring.intCast_sub] at mr
  have pw := zpow_pos (K := K) a.e
  have r0 := le_cast (K := K) (show (0 : Int) ≤ a.r by omega)
  rw [Ring.intCast_zero] at r0
  have px : 0 < v * 2 ^ a.e := mul_pos (by grind) pw
  have pm : 0 < (a.m : K) * 2 ^ a.e := mul_pos (by grind) pw
  refine ⟨px, ?_⟩
  have ex := hl _ px
  have em := hl _ pm
  generalize ln (v * 2 ^ a.e) = lx at *
  generalize ln ((a.m : K) * 2 ^ a.e) = lm at *
  unfold logRest at r
  split at r
  · next r0 =>
    have : lx = lm := by
      rw [r0, show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero] at v1 v2
      have : e lx = e lm := by rw [ex, em, show v = (a.m : K) by grind]
      apply Classical.byContradiction
      intro n
      rcases (show lx < lm ∨ lm < lx by grind) with c | c <;> have := exp_grows he ar c <;> grind
    have := add_sound hz (lit_sound 0) r
    rw [Ring.intCast_zero] at this
    rwa [show lm + 0 = lx by grind] at this
  · obtain ⟨d, hd, r⟩ := bind_ok r
    have fin : ∀ δ : K, -((a.r : Int) : K) ≤ δ * ((a.m : K) - ((a.r : Int) : K)) → δ * ((a.m : K) - ((a.r : Int) : K)) ≤ ((a.r : Int) : K) → Holds δ d := by
      intro δ b1 b2
      have h1 : Holds (δ * ((a.m : K) - ((a.r : Int) : K))) { m := 0, r := a.r, e := 0 } := by
        apply holds_zero <;> rw [Field.zpow_zero] <;> grind
      have h2 := point (K := K) (n := a.m - a.r) (e := 0)
      rw [Field.zpow_zero, Ring.intCast_sub] at h2
      have := (div_sound h1 h2 hd).2
      rwa [show δ * ((a.m : K) - ((a.r : Int) : K)) / (((a.m : K) - ((a.r : Int) : K)) * 1) = δ by grind] at this
    have done : Holds (lx - lm) d → Holds lx c := by
      intro h
      have := add_sound hz h r
      rwa [show lm + (lx - lm) = lx by grind] at this
    have g1 := exp_ge he ar (lx - lm)
    have g2 : 1 - (lx - lm) ≤ e (lm - lx) := by have := exp_ge he ar (lm - lx); grind
    have a1 := he.add lm (lx - lm)
    have a2 := he.add lx (lm - lx)
    rw [show lm + (lx - lm) = lx by grind, ex, em] at a1
    rw [show lx + (lm - lx) = lm by grind, ex, em] at a2
    have both : -((a.r : Int) : K) ≤ (lx - lm) * ((a.m : K) - ((a.r : Int) : K)) ∧ (lx - lm) * ((a.m : K) - ((a.r : Int) : K)) ≤ ((a.r : Int) : K) := by
      clear done fin
      generalize (2 : K) ^ a.e = P at *
      generalize e (lx - lm) = E1 at *
      generalize e (lm - lx) = E2 at *
      have a1 : v = (a.m : K) * E1 := by grind
      have a2 : (a.m : K) = v * E2 := by grind
      generalize lx - lm = δ at *
      generalize ((a.r : Int) : K) = R at *
      generalize (a.m : K) = M at *
      constructor
      · rcases Std.le_total (a := δ) (b := 0) with c | c
        · have m1 := OrderedRing.mul_nonneg (show 0 ≤ -δ by grind) (show 0 ≤ v - (M - R) by grind)
          have m2 := OrderedRing.mul_nonneg (show 0 ≤ E2 - (1 - δ) by grind) (show 0 ≤ v by grind)
          grind
        · have := OrderedRing.mul_nonneg c (Std.le_of_lt mr); grind
      · rcases Std.le_total (a := δ) (b := 0) with c | c
        · have := OrderedRing.mul_nonneg (show 0 ≤ -δ by grind) (Std.le_of_lt mr); grind
        · have m1 := OrderedRing.mul_nonneg c r0
          have m2 := OrderedRing.mul_nonneg (show 0 ≤ E1 - (1 + δ) by grind) (show 0 ≤ M by grind)
          grind
    exact done (fin _ both.1 both.2)

theorem logLong_sound {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {x : K} {a c : Ball} {p : Int} (hp : 0 < p)
    (hx : Holds x a) (r : logLong a p = .ok c) : 0 < x ∧ Holds (ln x) c := by
  unfold logLong at r
  split at r
  · cases r
  split at r
  · cases r
  next h1 =>
  obtain ⟨z, hz, r⟩ := bind_ok r
  have hz := logMiddle_sound he ar hl (by omega) hp hz
  rw [show ((a.m.toNat : Nat) : Int) = a.m by omega] at hz
  exact logRest_sound he ar hl h1 hx hz r

end
end Edoxa.Ball
