/-
The search of `above_on` and `above_in` ends (`pieces_ends`; Box.lean has that its answers are right).

If it did not, one half of the box would be undecided whatever the number of cuts, one half of this, and so on. Every eighth cut is through the widest
interval, and so these pieces shrink to a place x (`widths_small`). There the boxes become as exact as one likes, as they take more and more bits, and each
test and the last comparison are decided for a small enough piece with x in it (`code_tends`), so the search did stop there.

Asked for: F has a value at each x of the box, also by an answer whose bound is met exactly (`Safe`); and the question is settled there (`Settled`): all
these values are above L, or a right one is not. Without tests it is enough that F has a value everywhere (`formula_ends`). A function may fail the second only
where a tested number is exactly a bound of its test, and the value is above L with one answer and not with the other.
Assumed: numbers as the real ones, where intervals, one in the other, have a common number (`Nested`) and no number is above all powers of 2; and tools whose
errors go to 0 along the search (`Exact`, which follows from a bound on the errors, `exact_of_errors`).
Not covered: the limits that the library sets, on the depth and on the number of pieces; it stops there with an error.
-/
import EdoxaProofs.Box
namespace Edoxa.Box
open Lean.Grind Edoxa.Ball

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
open Classical

/-! ### Limits -/

theorem above_zero {a b : K} (h : 0 < a ∧ 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos h.1 (Field.IsOrdered.inv_pos_iff.mpr h.2)


def Close (ε x y : K) : Prop := -ε ≤ x - y ∧ x - y ≤ ε
def Tends (u : Nat → K) (y : K) : Prop := ∀ ε, 0 < ε → ∃ N, ∀ k, N ≤ k → Close ε (u k) y
/-- From some k on. -/
def Ev (p : Nat → Prop) : Prop := ∃ N, ∀ k, N ≤ k → p k

theorem Ev.and {p q : Nat → Prop} (a : Ev p) (b : Ev q) : Ev fun k => p k ∧ q k := by
  obtain ⟨N, a⟩ := a
  obtain ⟨M, b⟩ := b
  exact ⟨max N M, fun k h => ⟨a k (by omega), b k (by omega)⟩⟩
theorem Ev.imp {p q : Nat → Prop} (a : Ev p) (h : ∀ k, p k → q k) : Ev q := by
  obtain ⟨N, a⟩ := a
  exact ⟨N, fun k l => h k (a k l)⟩
theorem Ev.of {p : Nat → Prop} (h : ∀ k, p k) : Ev p := ⟨0, fun k _ => h k⟩

theorem tends_const (y : K) : Tends (fun _ => y) y := fun ε h => ⟨0, fun _ _ => by unfold Close; constructor <;> grind⟩
theorem tends_add {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) : Tends (fun k => u k + v k) (x + y) := by
  intro ε h
  refine ((show Ev _ from a (ε / 2) (by grind)).and (b (ε / 2) (by grind))).imp fun k h => ?_
  unfold Close at *; constructor <;> grind
theorem tends_neg {u : Nat → K} {x : K} (a : Tends u x) : Tends (fun k => -u k) (-x) := by
  intro ε h
  refine (show Ev _ from a ε h).imp fun k h => ?_
  unfold Close at *; constructor <;> grind
theorem tends_of_ev {u v : Nat → K} {x : K} (a : Tends u x) (e : Ev fun k => v k = u k) : Tends v x := by
  intro ε h
  exact ((show Ev _ from a ε h).and e).imp fun k h => by rw [h.2]; exact h.1
/-- v is one of two that have the same limit. -/
theorem tends_or {u v w : Nat → K} {x : K} (a : Tends u x) (b : Tends v x) (e : Ev fun k => w k = u k ∨ w k = v k) : Tends w x := by
  intro ε h
  refine (((show Ev _ from a ε h).and (b ε h)).and e).imp fun k h => ?_
  rcases h.2 with q | q <;> rw [q]
  · exact h.1.1
  · exact h.1.2
theorem tends_if {u v : Nat → K} {x : K} (a : Tends u x) (b : Tends v x) (c : Nat → Prop) : Tends (fun k => if c k then u k else v k) x :=
  tends_or a b (.of fun k => by split <;> simp)
theorem ev_gt {u : Nat → K} {x c : K} (a : Tends u x) (h : c < x) : Ev fun k => c < u k :=
  (show Ev _ from a ((x - c) / 2) (by grind)).imp fun k h => by unfold Close at h; grind
theorem ev_lt {u : Nat → K} {x c : K} (a : Tends u x) (h : x < c) : Ev fun k => u k < c :=
  (show Ev _ from a ((c - x) / 2) (by grind)).imp fun k h => by unfold Close at h; grind
theorem ev_lt2 {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) (h : x < y) : Ev fun k => u k < v k :=
  ((ev_lt a (c := (x + y) / 2) (by grind)).and (ev_gt b (c := (x + y) / 2) (by grind))).imp fun k h => by grind
/-- It stays within bounds. -/
theorem ev_bound {u : Nat → K} {x : K} (a : Tends u x) : ∃ c, 0 < c ∧ (-c ≤ x ∧ x ≤ c) ∧ Ev fun k => -c ≤ u k ∧ u k ≤ c := by
  have q : x ≤ abs x ∧ -x ≤ abs x ∧ 0 ≤ abs x := by unfold abs; split <;> refine ⟨?_, ?_, ?_⟩ <;> grind
  exact ⟨abs x + 1, by grind, by constructor <;> grind, (show Ev _ from a 1 (by grind)).imp fun k h => by unfold Close at h; constructor <;> grind⟩

/-- As close as c times as close. -/
theorem tends_of_le {u v : Nat → K} {x y c : K} (c0 : 0 < c) (a : Tends u x)
    (e : ∀ ε, 0 < ε → Ev fun k => Close ε (u k) x → Close (c * ε) (v k) y) : Tends v y := by
  intro ε h
  have p : 0 < ε / c := above_zero (⟨h, c0⟩)
  refine ((show Ev _ from a (ε / c) p).and (e (ε / c) p)).imp fun k h => ?_
  have := h.2 h.1
  rwa [show c * (ε / c) = ε by grind] at this

theorem mul_small {a b c ε : K} (c0 : 0 ≤ c) (ha : -c ≤ a ∧ a ≤ c) (hb : -ε ≤ b ∧ b ≤ ε) : -(c * ε) ≤ a * b ∧ a * b ≤ c * ε := by
  have := OrderedRing.mul_nonneg (show 0 ≤ c - a by grind) (show 0 ≤ ε - b by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ c - a by grind) (show 0 ≤ ε + b by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ c + a by grind) (show 0 ≤ ε - b by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ c + a by grind) (show 0 ≤ ε + b by grind)
  constructor <;> grind

theorem tends_scale {u : Nat → K} {x : K} (a : Tends u x) (y : K) : Tends (fun k => u k * y) (x * y) := by
  obtain ⟨c, c0, hc, _⟩ := ev_bound (tends_const y)
  refine tends_of_le c0 a fun ε _ => .of fun k h => ?_
  have := mul_small (Std.le_of_lt c0) hc h
  unfold Close; constructor <;> grind
theorem tends_mul {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) : Tends (fun k => u k * v k) (x * y) := by
  obtain ⟨c, c0, _, hc⟩ := ev_bound a
  have p : Tends (fun k => u k * (v k - y)) 0 := by
    refine tends_of_le c0 b fun ε _ => hc.imp fun k hk h => ?_
    have := mul_small (Std.le_of_lt c0) hk h
    unfold Close; constructor <;> grind
  have := tends_add p (tends_scale a y)
  rw [show 0 + x * y = x * y by grind] at this
  exact tends_of_ev this (.of fun k => by grind)
theorem tends_inv {v : Nat → K} {y : K} (b : Tends v y) (y0 : y ≠ 0) : Tends (fun k => 1 / v k) (1 / y) := by
  have main : ∀ {v : Nat → K} {y : K}, Tends v y → 0 < y → Tends (fun k => 1 / v k) (1 / y) := by
    intro v y b y0
    have c0 : 0 < 2 / (y * y) := above_zero (⟨by grind, OrderedRing.mul_pos y0 y0⟩)
    refine tends_of_le c0 b fun ε e0 => (ev_gt b (c := y / 2) (by grind)).imp fun k hk h => ?_
    have v0 : 0 < v k := by grind
    have yv : 0 < y * v k := OrderedRing.mul_pos y0 v0
    have q : 1 / v k - 1 / y = (y - v k) / (y * v k) := by grind
    have up : ∀ t, t ≤ ε → t / (y * v k) ≤ 2 / (y * y) * ε := by
      intro t ht
      refine div_le' yv ?_
      have := OrderedRing.mul_nonneg (Std.le_of_lt c0) (Std.le_of_lt e0)
      have := OrderedRing.mul_nonneg this (OrderedRing.mul_nonneg (Std.le_of_lt y0) (show 0 ≤ v k - y / 2 by grind))
      have e : 2 / (y * y) * ε * (y * (y / 2)) = ε := by grind
      grind
    unfold Close at *
    rw [q]
    have a := up (y - v k) (by grind)
    have c := up (v k - y) (by grind)
    have : (v k - y) / (y * v k) = -((y - v k) / (y * v k)) := by grind
    constructor <;> grind
  rcases (show 0 < y ∨ 0 < -y by grind) with h | h
  · exact main b h
  · have := tends_neg (main (tends_neg b) h)
    rw [show -(1 / -y) = 1 / y by grind] at this
    exact tends_of_ev this (.of fun k => by grind)
theorem tends_div {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) (y0 : y ≠ 0) : Tends (fun k => u k / v k) (x / y) := by
  have := tends_mul a (tends_inv b y0)
  rw [show x * (1 / y) = x / y by grind] at this
  exact tends_of_ev this (.of fun k => by grind)
theorem tends_least {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) : Tends (fun k => least (u k) (v k)) (least x y) := by
  intro ε h
  refine ((show Ev _ from a ε h).and (b ε h)).imp fun k h => ?_
  have := least_le x y; have := least_le (u k) (v k)
  unfold Close at *; constructor <;> grind
theorem tends_greatest {u v : Nat → K} {x y : K} (a : Tends u x) (b : Tends v y) : Tends (fun k => greatest (u k) (v k)) (greatest x y) := by
  intro ε h
  refine ((show Ev _ from a ε h).and (b ε h)).imp fun k h => ?_
  have := le_greatest x y; have := le_greatest (u k) (v k)
  unfold Close at *; constructor <;> grind

/-! ### The functions have no jumps -/

theorem exp_tends {e : K → K} (he : IsExp e) (ar : Archimedean K) {u : Nat → K} {y : K} (a : Tends u y) : Tends (fun k => e (u k)) (e y) := by
  have c0 := exp_pos he (y + 1)
  refine tends_of_le c0 a fun ε e0 => (show Ev _ from a 1 (by grind)).imp fun k h1 h => ?_
  unfold Close at *
  have a1 := exp_up he ar (u k) y
  have a2 := exp_up he ar y (u k)
  have b1 := exp_le he ar (show u k ≤ y + 1 by grind)
  have b2 := exp_le he ar (show y ≤ y + 1 by grind)
  have p1 := exp_pos he (u k)
  have p2 := exp_pos he y
  have m1 := mul_small (c := e (y + 1)) (by grind) (show -e (y + 1) ≤ e y ∧ e y ≤ e (y + 1) by constructor <;> grind) h
  have m2 := mul_small (c := e (y + 1)) (by grind) (show -e (y + 1) ≤ e (u k) ∧ e (u k) ≤ e (y + 1) by constructor <;> grind) h
  constructor <;> grind

theorem log_tends {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {u : Nat → K} {y : K} (a : Tends u y) (y0 : 0 < y) :
    Tends (fun k => ln (u k)) (ln y) := by
  have c0 : 0 < 2 / y := above_zero (⟨by grind, y0⟩)
  refine tends_of_le c0 a fun ε e0 => (ev_gt a (c := y / 2) (by grind)).imp fun k hk h => ?_
  obtain ⟨t, ht, t0, q⟩ := log_steep he ar hl (v := ⟨y / 2, greatest (u k) y⟩) (show 0 < u k by grind) y0
    (by have := le_greatest (u k) y; constructor <;> dsimp only <;> grind) (by have := le_greatest (u k) y; constructor <;> dsimp only <;> grind)
  have t1 := ht.1
  dsimp only at t1
  have up : ∀ s, s ≤ ε → s / t ≤ 2 / y * ε := by
    intro s hs
    refine div_le' t0 ?_
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt c0) (Std.le_of_lt e0)) (show 0 ≤ t - y / 2 by grind)
    have : 2 / y * ε * (y / 2) = ε := by grind
    grind
  unfold Close at *
  rw [q]
  have a := up (u k - y) (by grind)
  have c := up (y - u k) (by grind)
  have : (y - u k) / t = -((u k - y) / t) := by grind
  constructor <;> grind

theorem arctan_tends {f : Functions K} (r : f.Right) {u : Nat → K} {y : K} (a : Tends u y) : Tends (fun k => f.at' (u k)) (f.at' y) := by
  intro ε h
  refine (show Ev _ from a ε h).imp fun k h => ?_
  unfold Close at *
  rcases Std.le_total (a := u k) (b := y) with l | l
  · have m := arctan_le r l; have := arctan_up r.trig r.arctan m; constructor <;> grind
  · have m := arctan_le r l; have := arctan_up r.trig r.arctan m; constructor <;> grind

theorem sqrt_tends {f : Functions K} (r : f.Right) {u : Nat → K} {y : K} (a : Tends u y) (y0 : 0 ≤ y) (u0 : Ev fun k => 0 ≤ u k) :
    Tends (fun k => f.sq (u k)) (f.sq y) := by
  intro ε h
  refine ((show Ev _ from a (ε * ε) (OrderedRing.mul_pos h h)).and u0).imp fun k h1 => ?_
  have p := r.root (u k) h1.2
  have q := r.root y y0
  have c := h1.1
  simp only [Close] at *
  generalize f.sq (u k) = s at *
  generalize f.sq y = t at *
  have main : ∀ s t : K, 0 ≤ t → s * s - t * t ≤ ε * ε → s - t ≤ ε := by
    intro s t t0 l
    apply Classical.byContradiction
    intro n
    have a := OrderedRing.mul_pos (show 0 < s - t - ε by grind) (show 0 < s - t + ε by grind)
    have b := OrderedRing.mul_nonneg t0 (show 0 ≤ s - t by grind)
    have : s * s - t * t - ε * ε = (s - t - ε) * (s - t + ε) + (t * (s - t) + t * (s - t)) := by grind
    grind
  have a := main s t q.1 (by grind)
  have b := main t s p.1 (by grind)
  constructor <;> grind

theorem wave_tends {f : Functions K} (r : f.Right) {u : Nat → K} {y : K} (a : Tends u y) :
    Tends (fun k => f.sn (u k)) (f.sn y) ∧ Tends (fun k => f.cs (u k)) (f.cs y) := by
  have small : ∀ {p q d ε : K}, Steep ⟨-1, 1⟩ p q d → (-ε ≤ d ∧ d ≤ ε) → -ε ≤ p - q ∧ p - q ≤ ε := by
    intro p q d ε h k
    obtain ⟨t, ht, e⟩ := h
    have := mul_small (a := t) (c := 1) (by grind) ht k
    rw [e]; constructor <;> grind
  constructor <;> intro ε h <;> refine (show Ev _ from a ε h).imp fun k h => ?_ <;> unfold Close at *
  · exact small (sin_steep r.trig r.ar (w := ⟨-1, 1⟩) fun t _ => (trig_unit r.trig t).2) h
  · have := cos_steep r.trig r.ar (w := ⟨-1, 1⟩) (a := u k) (b := y) fun t _ => (trig_unit r.trig t).1
    rw [show neg (⟨-1, 1⟩ : Box K) = ⟨-1, 1⟩ by unfold neg; congr 1; grind] at this
    exact small this h

/-! ### The boxes become as narrow as one likes -/

def Conv (b : Nat → Box K) (y : K) : Prop := Tends (fun k => (b k).lo) y ∧ Tends (fun k => (b k).hi) y

/-- Tools, one for each step, that become as exact as one likes. -/
structure Exact (w : Nat → Tools K) (f : Functions K) : Prop where
  dn : ∀ {u : Nat → K} {y : K}, Tends u y → Tends (fun k => (w k).o.dn (u k)) y
  up : ∀ {u : Nat → K} {y : K}, Tends u y → Tends (fun k => (w k).o.up (u k)) y
  num : ∀ {u : Nat → K} {y : K}, Tends u y → Conv (fun k => (w k).num (u k)) y
  enc : ∀ (g : Fn) {u : Nat → K} {x y : K}, Tends u x → Tends (fun k => f.of g (u k)) y → (Ev fun k => g.On (u k)) → Conv (fun k => (w k).enc g (u k)) y
  pi : Conv (fun k => (w k).pi) f.pi

theorem conv_if {a b : Nat → Box K} {y : K} (ha : Conv a y) (hb : Conv b y) (c : Nat → Prop) : Conv (fun k => if c k then a k else b k) y :=
  ⟨tends_or ha.1 hb.1 (.of fun k => by dsimp only; split <;> simp), tends_or ha.2 hb.2 (.of fun k => by dsimp only; split <;> simp)⟩
theorem conv_of_ev {a b : Nat → Box K} {y : K} (ha : Conv a y) (e : Ev fun k => b k = a k) : Conv b y :=
  ⟨tends_of_ev ha.1 (e.imp fun k h => by rw [h]), tends_of_ev ha.2 (e.imp fun k h => by rw [h])⟩
theorem conv_neg {a : Nat → Box K} {y : K} (h : Conv a y) : Conv (fun k => neg (a k)) (-y) := ⟨tends_neg h.2, tends_neg h.1⟩

section
variable {w : Nat → Tools K} {f : Functions K} (ex : Exact w f) {a b : Nat → Box K} {x y : K}

include ex in
theorem conv_add (ha : Conv a x) (hb : Conv b y) : Conv (fun k => add (w k).o (a k) (b k)) (x + y) :=
  ⟨ex.dn (tends_add ha.1 hb.1), ex.up (tends_add ha.2 hb.2)⟩
theorem conv_smaller (ha : Conv a x) (hb : Conv b y) : Conv (fun k => smaller (a k) (b k)) (least x y) := ⟨tends_least ha.1 hb.1, tends_least ha.2 hb.2⟩
theorem conv_larger (ha : Conv a x) (hb : Conv b y) : Conv (fun k => larger (a k) (b k)) (greatest x y) := ⟨tends_greatest ha.1 hb.1, tends_greatest ha.2 hb.2⟩
theorem conv_absolute (ha : Conv a x) : Conv (fun k => absolute (a k)) (abs x) := by
  rcases (show 0 < x ∨ x < 0 ∨ x = 0 by grind) with h | h | h
  · rw [show abs x = x by unfold abs; split <;> grind]
    exact conv_of_ev ha ((ev_gt ha.1 h).imp fun k h => by unfold absolute; rw [ite_eq_left (Std.le_of_lt h)])
  · rw [show abs x = -x by unfold abs; split <;> grind]
    exact conv_of_ev (conv_neg ha) (((ev_lt ha.1 h).and (ev_lt ha.2 h)).imp fun k h => by
      unfold absolute; rw [ite_eq_right (by have := h.1; grind), ite_eq_left (Std.le_of_lt h.2)])
  · subst h
    rw [show abs (0 : K) = 0 by unfold abs; split <;> grind]
    have n := conv_neg ha
    rw [show -(0 : K) = 0 by grind] at n
    have g := tends_greatest n.2 ha.2
    rw [show greatest (0 : K) 0 = 0 by unfold greatest; split <;> rfl] at g
    exact conv_of_ev (conv_if ha (conv_if n (b := fun k => ⟨0, greatest (-(a k).lo) (a k).hi⟩) ⟨tends_const 0, g⟩ fun k => (a k).hi ≤ 0) fun k => 0 ≤ (a k).lo)
      (.of fun k => rfl)

include ex in
theorem conv_mulPos (ha : Conv a x) (hb : Conv b y) : Conv (fun k => mulPos (w k).o (a k) (b k)) (x * y) :=
  ⟨ex.dn (tends_mul (tends_if ha.1 ha.2 fun k => 0 ≤ (b k).lo) hb.1), ex.up (tends_mul (tends_if ha.2 ha.1 fun k => 0 ≤ (b k).hi) hb.2)⟩
include ex in
theorem conv_mul (ha : Conv a x) (hb : Conv b y) : Conv (fun k => mul (w k).o (a k) (b k)) (x * y) := by
  have p1 := conv_mulPos ex ha hb
  have p2 := conv_neg (conv_mulPos ex (conv_neg ha) hb)
  have p3 := conv_mulPos ex hb ha
  have p4 := conv_neg (conv_mulPos ex (conv_neg hb) ha)
  rw [show -(-x * y) = x * y by grind] at p2
  rw [show y * x = x * y by grind] at p3
  rw [show -(-y * x) = x * y by grind] at p4
  have l : least (x * y) (x * y) = x * y := by unfold least; split <;> rfl
  have g : greatest (x * y) (x * y) = x * y := by unfold greatest; split <;> rfl
  have p5 : Conv (fun k => (⟨least ((w k).o.dn ((a k).lo * (b k).hi)) ((w k).o.dn ((a k).hi * (b k).lo)),
      greatest ((w k).o.up ((a k).lo * (b k).lo)) ((w k).o.up ((a k).hi * (b k).hi))⟩ : Box K)) (x * y) := by
    have q1 := tends_least (ex.dn (tends_mul ha.1 hb.2)) (ex.dn (tends_mul ha.2 hb.1))
    have q2 := tends_greatest (ex.up (tends_mul ha.1 hb.1)) (ex.up (tends_mul ha.2 hb.2))
    rw [l] at q1; rw [g] at q2
    exact ⟨q1, q2⟩
  exact conv_of_ev (conv_if p1 (conv_if p2 (conv_if p3 (conv_if p4 p5 fun k => (b k).hi ≤ 0) fun k => 0 ≤ (b k).lo) fun k => (a k).hi ≤ 0) fun k => 0 ≤ (a k).lo)
    (.of fun k => rfl)
include ex in
theorem conv_square (ha : Conv a x) : Conv (fun k => square (w k).o (a k)) (x * x) := by
  have h := conv_absolute ha
  have := (⟨ex.dn (tends_mul h.1 h.1), ex.up (tends_mul h.2 h.2)⟩ : Conv (fun k => square (w k).o (a k)) (abs x * abs x))
  rwa [show abs x * abs x = x * x by unfold abs; split <;> grind] at this

include ex in
theorem conv_div (ha : Conv a x) (hb : Conv b y) (y0 : y ≠ 0) :
    ∃ v, (Ev fun k => div (w k).o (a k) (b k) = some (v k)) ∧ Conv v (x / y) := by
  have pos : ∀ {a b : Nat → Box K} {x y : K}, Conv a x → Conv b y → y ≠ 0 → Conv (fun k => divPos (w k).o (a k) (b k)) (x / y) :=
    fun ha hb y0 => ⟨ex.dn (tends_div ha.1 (tends_if hb.2 hb.1 _) y0), ex.up (tends_div ha.2 (tends_if hb.1 hb.2 _) y0)⟩
  have p := pos (conv_neg ha) (conv_neg hb) (by grind)
  rw [show -x / -y = x / y by grind] at p
  refine ⟨_, ?_, conv_if p (pos ha hb y0) fun k => (b k).lo < 0⟩
  have out : Ev fun k => ¬((b k).lo ≤ 0 ∧ 0 ≤ (b k).hi) := by
    rcases (show 0 < y ∨ y < 0 by grind) with h | h
    · exact (ev_gt hb.1 h).imp fun k h => by grind
    · exact (ev_lt hb.2 h).imp fun k h => by grind
  exact out.imp fun k h => by unfold div; rw [ite_eq_right h]; split <;> rfl

theorem conv_wave {c : K} {u v : Nat → Int} (ha : Conv a c) (hb : Conv b c) (hc : -1 ≤ c ∧ c ≤ 1)
    (h : Ev fun k => ¬ u k < v k ∧ (u k = v k → c = if v k % 2 = 0 then 1 else -1)) : Conv (fun k => wave (a k) (b k) (u k) (v k)) c := by
  have l := tends_least ha.1 hb.1
  have g := tends_greatest ha.2 hb.2
  rw [show least c c = c by unfold least; split <;> rfl] at l
  rw [show greatest c c = c by unfold greatest; split <;> rfl] at g
  have l1 : Tends (fun k => if u k = v k ∧ ¬ v k % 2 = 0 then -1 else (both (a k) (b k)).lo) c :=
    tends_or l (tends_const c) (h.imp fun k h => by
      split
      next q => right; have := h.2 q.1; grind
      · left; rfl)
  have g1 : Tends (fun k => if u k = v k ∧ v k % 2 = 0 then 1 else (both (a k) (b k)).hi) c :=
    tends_or g (tends_const c) (h.imp fun k h => by
      split
      next q => right; have := h.2 q.1; grind
      · left; rfl)
  have l2 := tends_greatest l1 (tends_const (-1))
  have g2 := tends_least g1 (tends_const 1)
  rw [show greatest c (-1) = c by unfold greatest; split <;> grind] at l2
  rw [show least c 1 = c by unfold least; split <;> grind] at g2
  refine conv_of_ev (a := fun k => ⟨_, _⟩) ⟨l2, g2⟩ (h.imp fun k h => ?_)
  unfold wave
  rw [ite_eq_right h.1]
  dsimp only
  generalize both (a k) (b k) = z
  unfold common
  by_cases e : u k = v k
  · by_cases o : v k % 2 = 0
    · rw [ite_eq_left e, ite_eq_left o, ite_eq_right (show ¬(u k = v k ∧ ¬v k % 2 = 0) from fun h => h.2 o), ite_eq_left (show u k = v k ∧ v k % 2 = 0 from ⟨e, o⟩)]; rfl
    · rw [ite_eq_left e, ite_eq_right o, ite_eq_left (show u k = v k ∧ ¬v k % 2 = 0 from ⟨e, o⟩), ite_eq_right (show ¬(u k = v k ∧ v k % 2 = 0) from fun h => o h.2)]; rfl
  · rw [ite_eq_right e, ite_eq_right (show ¬(u k = v k ∧ ¬v k % 2 = 0) from fun h => e h.1), ite_eq_right (show ¬(u k = v k ∧ v k % 2 = 0) from fun h => e h.1)]; rfl

/-- The multiples of pi that `wave` is told of: only one, and only if x is there. -/
theorem turns_tends {fl : Nat → K → Int} (hf : ∀ k, Floor (fl k)) {t : Nat → Box K} {y : K} (ht : Conv t y) :
    Ev fun k => ¬ -fl k (-(t k).lo) < fl k (t k).hi ∧ (-fl k (-(t k).lo) = fl k (t k).hi → y = ((fl k (t k).hi : Int) : K)) := by
  have F := hf 0
  generalize hm : fl 0 y = m
  have m1 := F.le y
  have m2 := F.lt y
  rw [hm] at m1 m2
  have low : ∀ k (z : K) (j : Int), z < (j : K) + 1 → fl k z ≤ j := by
    intro k z j h
    apply Classical.byContradiction
    intro n
    have := le_cast (K := K) (show j + 1 ≤ fl k z by omega)
    have q := (hf k).le z
    rw [Ring.intCast_add, Ring.intCast_one] at this
    grind
  by_cases e : y = (m : K)
  · refine ((ev_gt ht.1 (c := (m : K) - 1) (by grind)).and (ev_lt ht.2 (c := (m : K) + 1) (by grind))).imp fun k h => ?_
    have a := low k (-(t k).lo) (-m) (by rw [Ring.intCast_neg]; grind)
    have b := low k (t k).hi m (by grind)
    refine ⟨by omega, fun q => ?_⟩
    rw [show fl k (t k).hi = m by omega]; exact e
  · refine (((ev_gt ht.1 (c := (m : K)) (by grind)).and (ev_lt ht.2 (c := (m : K) + 1) (by grind)))).imp fun k h => ?_
    have a := low k (-(t k).lo) (-(m + 1)) (by rw [Ring.intCast_neg, Ring.intCast_add, Ring.intCast_one]; grind)
    have b := low k (t k).hi m (by grind)
    exact ⟨by omega, fun q => by omega⟩

include ex in
/-- For a box that is about to be a place below 0, the root says nothing. -/
theorem conv_function (r : f.Right) (hw : ∀ k, (w k).Right f) {g : Fn} (ha : Conv a x) (on : g.On x) :
    ∃ v, (Ev fun k => function (w k) g (a k) = some (v k) ∨ function (w k) g (a k) = none ∧ ¬(a k).Has x) ∧ Conv v (f.of g x) := by
  have rise : ∀ {g : Fn} {a : Nat → Box K}, Conv a x → (∀ {u : Nat → K}, Tends u x → (Ev fun k => g.On (u k)) → Tends (fun k => f.of g (u k)) (f.of g x)) →
      (Ev fun k => g.On (a k).lo) → (Ev fun k => g.On (a k).hi) → Conv (fun k => rising ((w k).enc g) (a k)) (f.of g x) :=
    fun ha c o1 o2 => ⟨(ex.enc _ ha.1 (c ha.1 o1) o1).1, (ex.enc _ ha.2 (c ha.2 o2) o2).2⟩
  have p0 : f.pi ≠ 0 := by have := r.isPi.low; grind
  cases g <;> simp only [function, Fn.On] at *
  case sqrt =>
    have cut : ∀ {u : Nat → K}, Tends u x → Tends (fun k => if u k < 0 then 0 else u k) x := fun h ε e0 => (show Ev _ from h ε e0).imp fun k h => by
      unfold Close at *; dsimp only; split <;> constructor <;> grind
    have c : Conv (fun k => (⟨if (a k).lo < 0 then 0 else (a k).lo, if (a k).hi < 0 then 0 else (a k).hi⟩ : Box K)) x := ⟨cut ha.1, cut ha.2⟩
    refine ⟨_, .of fun k => ?_, rise (g := .sqrt) c (fun hu o => sqrt_tends r hu on o) (.of fun k => ?_) (.of fun k => ?_)⟩
    · by_cases h : (a k).hi < 0
      · exact .inr ⟨by rw [ite_eq_left h], fun q => by have := q.2; grind⟩
      · left; rw [ite_eq_right h, ite_eq_right h]
    · simp only; split <;> grind
    · simp only; split <;> grind
  case log =>
    refine ⟨_, (ev_gt ha.1 on).imp fun k h => .inl (by rw [ite_eq_left h]), rise (g := .log) ha (fun hu _ => log_tends r.exp r.ar r.log hu on) (ev_gt ha.1 on) (ev_gt ha.2 on)⟩
  case exp => exact ⟨_, .of fun k => .inl rfl, rise (g := .exp) ha (fun hu _ => exp_tends r.exp r.ar hu) (.of fun _ => trivial) (.of fun _ => trivial)⟩
  case arctan => exact ⟨_, .of fun k => .inl rfl, rise (g := .arctan) ha (fun hu _ => arctan_tends r hu) (.of fun _ => trivial) (.of fun _ => trivial)⟩
  case sin =>
    obtain ⟨t, ht, ct⟩ := conv_div ex ha ex.pi p0
    have hh : Conv (fun _ : Nat => (⟨-(1 / 2), -(1 / 2)⟩ : Box K)) (-(1 / 2)) := ⟨tends_const _, tends_const _⟩
    have q := turns_tends (fun k => (hw k).fl) (conv_add ex ct hh)
    refine ⟨_, ht.imp fun k h => .inl (by simp only [turns, h, Option.map, ite_true]),
      conv_wave (ex.enc .sin ha.1 (wave_tends r ha.1).1 (.of fun _ => trivial)) (ex.enc .sin ha.2 (wave_tends r ha.2).1 (.of fun _ => trivial)) (trig_unit r.trig x).1 (q.imp fun k h => ⟨h.1, fun e => ?_⟩)⟩
    have h := h.2 e
    generalize (w k).fl _ = m at h ⊢
    have := (turned r.trig r.isPi 0 m).1
    rw [show 0 + (m : K) * f.pi = x - f.pi / 2 by rw [← h]; grind, half_pi r.trig r.isPi, r.trig.one] at this
    simp only [Functions.of]; rw [this]; unfold par; grind
  case cos =>
    obtain ⟨t, ht, ct⟩ := conv_div ex ha ex.pi p0
    have q := turns_tends (fun k => (hw k).fl) ct
    refine ⟨_, ht.imp fun k h => .inl (by simp only [turns, h, Option.map, Bool.false_eq_true, ite_false]),
      conv_wave (ex.enc .cos ha.1 (wave_tends r ha.1).2 (.of fun _ => trivial)) (ex.enc .cos ha.2 (wave_tends r ha.2).2 (.of fun _ => trivial)) (trig_unit r.trig x).2 (q.imp fun k h => ⟨h.1, fun e => ?_⟩)⟩
    have h := h.2 e
    generalize (w k).fl _ = m at h ⊢
    have := (turned r.trig r.isPi 0 m).1
    rw [show 0 + (m : K) * f.pi = x by rw [← h]; grind, r.trig.one] at this
    simp only [Functions.of]; rw [this]; unfold par; grind
end

/-! ### The walk, and what it tells of a test -/

section
variable {ι : Type} [Inhabited ι] {f : Functions K} (r : f.Right) {w : Nat → Tools K} (ex : Exact w f) (hw : ∀ k, (w k).Right f)

include r ex hw in
/-- The box for the piece and the one for its middle. -/
theorem walk_tends {arg : Nat → ι → Slope ι K} {x : ι → K} (ha : ∀ i, Conv (fun k => (arg k i).v) (x i)) (hc : ∀ i, Conv (fun k => (arg k i).c) (x i))
    (hh : ∀ k i, (arg k i).v.Has (x i)) (e : Expr ι K) :
    e.Defined f x → ∃ v c, (Ev fun k => ∃ z, walk (w k) (arg k) e = some z ∧ z.v = v k ∧ z.c = c k) ∧ Conv v (e.value f x) ∧ Conv c (e.value f x) := by
  induction e with
  | arg i => exact fun _ => ⟨_, _, .of fun k => ⟨_, rfl, rfl, rfl⟩, ha i, hc i⟩
  | num y => exact fun _ => ⟨_, _, .of fun k => ⟨_, rfl, rfl, rfl⟩, ex.num (tends_const y), ex.num (tends_const y)⟩
  | neg a ih =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := ih d
    exact ⟨_, _, h.imp fun k ⟨z, h, e, e'⟩ => by rw [← e, ← e']; exact ⟨_, by simp only [walk, h, Option.map_some]; rfl, rfl, rfl⟩, conv_neg cv, conv_neg cc⟩
  | abs a ih =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := ih d
    exact ⟨_, _, h.imp fun k ⟨z, h, e, e'⟩ => by rw [← e, ← e']; exact ⟨_, by simp only [walk, h, Option.map_some]; rfl, rfl, rfl⟩, conv_absolute cv, conv_absolute cc⟩
  | square a ih =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := ih d
    exact ⟨_, _, h.imp fun k ⟨z, h, e, e'⟩ => by rw [← e, ← e']; exact ⟨_, by simp only [walk, h, Option.map_some]; rfl, rfl, rfl⟩, conv_square ex cv, conv_square ex cc⟩
  | add a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2
    exact ⟨_, _, (h.and h').imp fun k ⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩ => by
      rw [← e, ← e', ← e1, ← e1']; exact ⟨_, by simp only [walk, h, h', Option.map_some, Option.bind_some]; rfl, rfl, rfl⟩, conv_add ex cv cv', conv_add ex cc cc'⟩
  | sub a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2
    rw [show (Expr.sub a b).value f x = a.value f x + -b.value f x by simp only [Expr.value]; grind]
    exact ⟨_, _, (h.and h').imp fun k ⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩ => by
      rw [← e, ← e', ← e1, ← e1']; exact ⟨_, by simp only [walk, h, h', Option.map_some, Option.bind_some]; rfl, rfl, rfl⟩, conv_add ex cv (conv_neg cv'), conv_add ex cc (conv_neg cc')⟩
  | mul a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2
    exact ⟨_, _, (h.and h').imp fun k ⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩ => by
      rw [← e, ← e', ← e1, ← e1']; exact ⟨_, by simp only [walk, h, h', Option.map_some, Option.bind_some]; rfl, rfl, rfl⟩, conv_mul ex cv cv', conv_mul ex cc cc'⟩
  | min a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2
    exact ⟨_, _, (h.and h').imp fun k ⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩ => by
      rw [← e, ← e', ← e1, ← e1']; exact ⟨_, by simp only [walk, h, h', Option.map_some, Option.bind_some]; rfl, rfl, rfl⟩, conv_smaller cv cv', conv_smaller cc cc'⟩
  | max a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2
    exact ⟨_, _, (h.and h').imp fun k ⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩ => by
      rw [← e, ← e', ← e1, ← e1']; exact ⟨_, by simp only [walk, h, h', Option.map_some, Option.bind_some]; rfl, rfl, rfl⟩, conv_larger cv cv', conv_larger cc cc'⟩
  | div a b iha ihb =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := iha d.1
    obtain ⟨v', c', h', cv', cc'⟩ := ihb d.2.1
    obtain ⟨u, hu, cu⟩ := conv_div ex cv cv' d.2.2
    obtain ⟨u', hu', cu'⟩ := conv_div ex cc cc' d.2.2
    exact ⟨u, u', ((h.and h').and (hu.and hu')).imp fun k ⟨⟨⟨z, h, e, e1⟩, z', h', e', e1'⟩, q, q'⟩ => by
      rw [← e, ← e'] at q; rw [← e1, ← e1'] at q'
      exact ⟨_, by simp only [walk, h, h', q, q', Option.map_some, Option.bind_some, Option.getD_some]; rfl, rfl, rfl⟩, cu, cu'⟩
  | fn g a ih =>
    intro d
    obtain ⟨v, c, h, cv, cc⟩ := ih d.1
    obtain ⟨u, hu, cu⟩ := conv_function ex r hw (g := g) cv d.2
    obtain ⟨u', hu', cu'⟩ := conv_function ex r hw (g := g) cc d.2
    refine ⟨u, _, ((h.and hu).and hu').imp fun k ⟨⟨⟨z, h, e, e1⟩, q⟩, q'⟩ => ?_, cu, conv_if cu cu' fun k => function (w k) g (c k) = none⟩
    have has := (value_sound r (hw k) (hh k) a (defined_roots a d.1) h).2
    rw [e] at has
    have q := q.resolve_right fun n => n.2 has
    rw [← e] at q; rw [← e1] at q' ⊢
    refine ⟨_, by simp only [walk, h, q, Option.map_some, Option.bind_some]; rfl, rfl, ?_⟩
    dsimp only
    rcases q' with q' | q'
    · rw [q', ite_eq_right (by simp)]; rfl
    · rw [q'.1, ite_eq_left rfl]; rfl

theorem narrow_within (w : Tools K) (I : List ι) (z : Slope ι K) (arg : ι → Slope ι K) : z.v.lo ≤ (narrow w I z arg).lo ∧ (narrow w I z arg).hi ≤ z.v.hi := by
  unfold narrow
  split
  · constructor <;> grind
  next s _ => exact ⟨(le_greatest _ _).1, (least_le _ _).1⟩

/-- What is known in the end of a number V that is tested. -/
structure Say.Full (s : Say) (L R v : K) : Prop where
  left : v < R → s.left = true
  right : L < v → s.right = true
  noLeft : R < v → s.someLeft = false
  noRight : v < L → s.someRight = false

/-- Pieces that shrink to the place x, with a place in each. -/
structure Shrinks (A B M : Nat → ι → K) (x : ι → K) : Prop where
  a : ∀ i, Tends (fun k => A k i) (x i)
  b : ∀ i, Tends (fun k => B k i) (x i)
  on : ∀ k, Within (A k) (B k) x
  mid : ∀ k, Within (A k) (B k) (M k)

variable {A B M : Nat → ι → K} {x : ι → K} (sh : Shrinks A B M x)

include sh in
theorem Shrinks.m (i : ι) : Tends (fun k => M k i) (x i) := by
  intro ε h
  refine ((show Ev _ from sh.a i ε h).and (sh.b i ε h)).imp fun k h => ?_
  have := sh.mid k i
  unfold Close at *; constructor <;> grind

include r ex hw sh in
theorem says_tends (I : List ι) {L R : K} {e : Expr ι K} (n : Say → Bool) (d : e.Defined f x) :
    Ev fun k => ∃ s, says (w k) I (A k) (B k) (M k) L R e n = some s ∧ s.Full L R (e.value f x) := by
  obtain ⟨v, _, h, c, _⟩ := walk_tends r ex hw (arg := fun k => argument (w k) (A k) (B k) (M k)) (x := x)
    (fun i => ⟨(ex.num (sh.a i)).1, (ex.num (sh.b i)).2⟩) (fun i => ex.num (sh.m i)) (fun k i => argument_has (hw k) (sh.on k) i) e d
  have l := ex.num (tends_const L)
  have u := ex.num (tends_const R)
  generalize e.value f x = y at *
  have H : Ev fun k => (y < R → (v k).hi < ((w k).num R).lo) ∧ (L < y → ((w k).num L).hi < (v k).lo) ∧ (R < y → ((w k).num R).hi < (v k).lo) ∧
      (y < L → (v k).hi < ((w k).num L).lo) := by
    have imp : ∀ {p : Prop} {q : Nat → Prop}, (p → Ev q) → Ev fun k => p → q k := by
      intro p q h
      by_cases c : p
      · exact (h c).imp fun k h _ => h
      · exact .of fun k h => absurd h c
    exact (imp fun h => ev_lt2 c.2 u.1 h).and ((imp fun h => ev_lt2 l.2 c.1 h).and ((imp fun h => ev_lt2 u.2 c.1 h).and (imp fun h => ev_lt2 c.2 l.1 h)))
  refine (h.and H).imp fun k ⟨⟨z, h, e, _⟩, h1, h2, h3, h4⟩ => ?_
  have full : ∀ b : Box K, (v k).lo ≤ b.lo → b.hi ≤ (v k).hi → (say (w k) L R b).Full L R y := by
    intro b p q
    constructor <;> intro o <;> simp only [say, decide_eq_true_eq, Bool.not_eq_false', decide_eq_true_eq]
    · have := h1 o; grind
    · have := h2 o; grind
    · have := h3 o; grind
    · have := h4 o; grind
  refine ⟨_, by simp only [says, h, Option.map_some]; rfl, ?_⟩
  have nw := narrow_within (w k) I z (argument (w k) (A k) (B k) (M k))
  rw [e] at nw
  split
  · exact full _ (by rw [e]; grind) (by rw [e]; grind)
  · exact full _ nw.1 nw.2

include r ex hw sh in
theorem answers_tends (I : List ι) {L R : K} {e : Expr ι K} (d : e.Defined f x) :
    Ev fun k => ∃ s, answers (w k) I (A k) (B k) (M k) L R e = some s ∧ s.Full L R (e.value f x) := by
  have g := says_tends r ex hw sh I (L := L) (R := R) plain d
  cases e with
  | arg i =>
    have imp : ∀ {p : Prop} {q : Nat → Prop}, (p → Ev q) → Ev fun k => p → q k := by
      intro p q h
      by_cases c : p
      · exact (h c).imp fun k h _ => h
      · exact .of fun k h => absurd h c
    have H := (imp fun h => ev_lt (sh.b i) (c := R) h).and ((imp fun h => ev_gt (sh.a i) (c := L) h).and ((imp fun h => ev_gt (sh.a i) (c := R) h).and (imp fun h => ev_lt (sh.b i) (c := L) h)))
    refine H.imp fun k ⟨h1, h2, h3, h4⟩ => ⟨_, rfl, ?_⟩
    constructor <;> intro o <;> simp only [sayArg, decide_eq_true_eq, decide_eq_false_iff_not, Expr.value] at *
    · exact h1 o
    · exact h2 o
    · have := h3 o; grind
    · have := h4 o; grind
  | _ => exact g

/-! ### Near a place where the question is settled, a small piece is decided -/

/-- The bounds of a test are in order. -/
def Prog.Ordered : Prog ι K → Prop
  | .ret _ => True
  | .test l r _ p q => l < r ∧ p.Ordered ∧ q.Ordered

/-- y is a value of F x if an answer counts as right at its bound too. -/
def Prog.Might (f : Functions K) (x : ι → K) (y : K) : Prog ι K → Prop
  | .ret e => y = e.value f x
  | .test l r e p q => e.value f x ≤ r ∧ p.Might f x y ∨ l ≤ e.value f x ∧ q.Might f x y

/-- There is a value, whichever of these answers comes. -/
def Prog.Safe (f : Functions K) (x : ι → K) : Prog ι K → Prop
  | .ret e => e.Defined f x
  | .test l r e p q => e.Defined f x ∧ (e.value f x ≤ r → p.Safe f x) ∧ (l ≤ e.value f x → q.Safe f x)

/-- All values are above L, or a right one is not. What is left out: that only an answer whose bound is met exactly gives such a value. -/
def Settled (f : Functions K) (F : Prog ι K) (L : K) (x : ι → K) : Prop := (∀ y, F.Might f x y → L < y) ∨ ∃ y, F.Gives f x y ∧ y ≤ L

theorem safe_roots (F : Prog ι K) : F.Safe f x → F.Roots f x := by
  induction F with
  | ret e => exact defined_roots e
  | test l u e p q ihp ihq => exact fun h => ⟨defined_roots e h.1, fun c => ihp (h.2.1 (Std.le_of_lt c)), fun c => ihq (h.2.2 (Std.le_of_lt c))⟩

include r ex hw sh in
theorem code_tends {I : List ι} (hI : Whole I) {L R : K} (lr : L < R) (F : Prog ι K) : F.Ordered → F.Safe f x →
    ((∀ y, F.Might f x y → L < y) → Ev fun k => code (w k) I (A k) (B k) (M k) L R F = 2 ∨ code (w k) I (A k) (B k) (M k) L R F = 3) ∧
    ((∃ y, F.Gives f x y ∧ y ≤ L) → Ev fun k => code (w k) I (A k) (B k) (M k) L R F = 1) := by
  induction F with
  | ret e =>
    intro _ d
    have g := says_tends r ex hw sh I (L := L) (R := R) told d
    constructor
    · intro h
      refine g.imp fun k ⟨s, h1, h2⟩ => ?_
      have := h2.right (h _ rfl)
      simp only [code, h1, this]
      cases s.left <;> simp
    · intro ⟨y, h, l⟩
      rw [h.2] at l
      refine g.imp fun k ⟨s, h1, h2⟩ => ?_
      have a := h2.left (by grind)
      have b : s.right = false := by
        cases c : s.right with
        | false => rfl
        | true => have := (says_sound r (hw k) hI (sh.mid k) h1 (sh.on k) (defined_roots e d)).2.right c; grind
      simp [code, h1, a, b]
  | test l u e p q ihp ihq =>
    intro o d
    have g := answers_tends r ex hw sh I (L := l) (R := u) d.1
    have lu := o.1
    constructor
    · intro h
      have P : e.value f x ≤ u → Ev fun k => code (w k) I (A k) (B k) (M k) L R p = 2 ∨ code (w k) I (A k) (B k) (M k) L R p = 3 :=
        fun c => (ihp o.2.1 (d.2.1 c)).1 fun y hy => h y (.inl ⟨c, hy⟩)
      have Q : l ≤ e.value f x → Ev fun k => code (w k) I (A k) (B k) (M k) L R q = 2 ∨ code (w k) I (A k) (B k) (M k) L R q = 3 :=
        fun c => (ihq o.2.2 (d.2.2 c)).1 fun y hy => h y (.inr ⟨c, hy⟩)
      rcases (show e.value f x < l ∨ u < e.value f x ∨ l ≤ e.value f x ∧ e.value f x ≤ u by grind) with c | c | c
      · refine (g.and (P (by grind))).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_
        simp only [code, h1]
        rw [ite_eq_left ⟨h2.left (by grind), h2.noRight c⟩]; exact h3
      · refine (g.and (Q (by grind))).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_
        have n : s.left ≠ true := fun t => by have := (answers_sound r (hw k) hI (sh.mid k) h1 (sh.on k) (defined_roots e d.1)).2.left t; grind
        simp only [code, h1]
        rw [ite_eq_right fun t => n t.1, ite_eq_left ⟨h2.right (by grind), h2.noLeft c⟩]; exact h3
      · refine (g.and ((P c.2).and (Q c.1))).imp fun k ⟨⟨s, h1, h2⟩, h3, h4⟩ => ?_
        have some : s.left = true ∨ s.right = true := by
          rcases (show e.value f x < u ∨ l < e.value f x by grind) with t | t
          · exact .inl (h2.left t)
          · exact .inr (h2.right t)
        simp only [code, h1]
        split
        · exact h3
        split
        · exact h4
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp [h3, h4, some]
    · intro ⟨y, h, yl⟩
      rcases h.2 with ⟨c, h⟩ | ⟨c, h⟩
      · refine (g.and ((ihp o.2.1 (d.2.1 (Std.le_of_lt c))).2 ⟨y, h, yl⟩)).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_
        have a := h2.left c
        have b := (answers_sound r (hw k) hI (sh.mid k) h1 (sh.on k) (defined_roots e d.1)).2.noLeft
        have b : s.someLeft ≠ false := fun t => b t c
        simp [code, h1, h3, a, b]
      · refine (g.and ((ihq o.2.2 (d.2.2 (Std.le_of_lt c))).2 ⟨y, h, yl⟩)).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_
        have a := h2.right c
        have b := (answers_sound r (hw k) hI (sh.mid k) h1 (sh.on k) (defined_roots e d.1)).2.noRight
        have b : s.someRight ≠ false := fun t => b t c
        simp [code, h1, h3, a, b]
end

/-! ### The search -/

section
variable {ι : Type}

/-- Every sequence of intervals, each in the one before, has a number in all of them. It is so for the real numbers, not for the fractions. -/
def Nested (K : Type) [LE K] : Prop := ∀ a b : Nat → K, (∀ k, a k ≤ a (k + 1)) → (∀ k, b (k + 1) ≤ b k) → (∀ k, a k ≤ b k) → ∃ x, ∀ k, a k ≤ x ∧ x ≤ b k

/-- If one interval is halved at a time, and again and again it is the widest one, then all become as short as one likes. -/
theorem widths_small (ar : Archimedean K) {I : List ι} (hI : Whole I) {W : Nat → ι → K} (pos : ∀ k i, 0 ≤ W k i) {c : Nat → ι}
    (step : ∀ k j, W (k + 1) j = if j = c k then W k j / 2 else W k j) (fair : ∀ n, ∃ k, n ≤ k ∧ ∀ i, W k i ≤ W k (c k)) (i : ι) : Tends (fun k => W k i) 0 := by
  have down : ∀ i k m, W (k + m) i ≤ W k i := by
    intro i k m
    induction m with
    | zero => exact Std.le_refl _
    | succ m ih => have := step (k + m) i; have := pos (k + m) i; rw [show k + (m + 1) = k + m + 1 by omega]; grind
  have all : ∀ k, dot I (W (k + 1)) (fun _ => 1) = dot I (W k) (fun _ => 1) - W k (c k) / 2 := by
    intro k
    rw [show W (k + 1) = fun j => 1 * W k j + (-(W k (c k) / 2)) * (if j = c k then 1 else 0) by
      funext j; rw [step]; split
      next e => subst e; grind
      · grind]
    rw [dot_two, dot_unit hI.1 (hI.2 _)]; grind
  have sum0 : ∀ (I : List ι) k, 0 ≤ dot I (W k) (fun _ => 1) := by
    intro I k
    induction I with
    | nil => exact Std.le_refl _
    | cons j I ih => simp only [dot]; have := pos k j; grind
  intro ε e0
  refine Classical.byContradiction fun no => ?_
  have big : ∀ k, ε ≤ W k i := by
    intro k
    refine Classical.byContradiction fun h => no ⟨k, fun n hn => ?_⟩
    have := down i k (n - k)
    rw [show k + (n - k) = n by omega] at this
    have := pos n i
    unfold Close; constructor <;> grind
  have fall : ∀ m : Nat, ∃ k, dot I (W k) (fun _ => 1) + ((m : Int) : K) * (ε / 2) ≤ dot I (W 0) (fun _ => 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero]; grind⟩
    | succ m ih =>
      obtain ⟨k, h⟩ := ih
      obtain ⟨n, hn, w⟩ := fair k
      refine ⟨n + 1, ?_⟩
      have less : ∀ d, dot I (W (k + d)) (fun _ => 1) ≤ dot I (W k) (fun _ => 1) := by
        intro d
        induction d with
        | zero => exact Std.le_refl _
        | succ d ih => rw [← Nat.add_assoc, all]; have := pos (k + d) (c (k + d)); grind
      have l := less (n - k)
      rw [show k + (n - k) = n by omega] at l
      have := all n
      have := w i
      have := big n
      have q : (((m + 1 : Nat) : Int) : K) = ((m : Int) : K) + 1 := by rw [Int.natCast_add, Ring.intCast_add]; exact congrArg _ Ring.intCast_one
      rw [q]; grind
  obtain ⟨n, hn⟩ := ar (dot I (W 0) (fun _ => 1) / (ε / 2) + 1)
  obtain ⟨k, hk⟩ := fall (2 ^ n)
  have := sum0 I k
  have q : (((2 ^ n : Nat) : Int) : K) = 2 ^ n := by
    clear hk hn
    induction n with
    | zero => rw [Nat.pow_zero, Semiring.pow_zero]; exact Ring.intCast_one
    | succ n ih => rw [Nat.pow_succ, Semiring.pow_succ, Int.natCast_mul, Ring.intCast_mul, ih]; exact congrArg _ (by grind)
  rw [q] at hk
  generalize (2 : K) ^ n = t at hk hn
  generalize dot I (W 0) (fun _ => 1) = s at hk hn
  generalize dot I (W k) (fun _ => 1) = u at hk this
  have e : s / (ε / 2) * (ε / 2) = s := by rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm (ε / 2)⁻¹, Field.mul_inv_cancel (by grind)]; grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hn (show 0 ≤ ε / 2 by grind)
  grind

variable {w : (ι → K) → (ι → K) → Nat → Tools K} {which : (ι → K) → (ι → K) → Nat → ι} {I : List ι} {L R : K} {F : Prog ι K}

/-- More fuel changes no answer. -/
theorem pieces_more (n : Nat) : ∀ {d : Nat} {A B : ι → K} {e : Option (ι → K)}, pieces w which I L R F n d A B = some e → ∀ m, n ≤ m → pieces w which I L R F m d A B = some e := by
  induction n with
  | zero =>
    intro d A B e h m _
    unfold pieces at h ⊢
    dsimp only at h ⊢
    split at h
    next c => rw [ite_eq_left c]; exact h
    next c =>
    rw [ite_eq_right c]
    split at h
    next c => rw [ite_eq_left c]; exact h
    next c =>
    rw [ite_eq_right c]
    split at h
    next q => exact h
    · cases h
  | succ n ih =>
    intro d A B e h m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold pieces at h ⊢
    dsimp only at h ⊢
    split at h
    next c => rw [ite_eq_left c]; exact h
    next c =>
    rw [ite_eq_right c]
    split at h
    next c => rw [ite_eq_left c]; exact h
    next c =>
    rw [ite_eq_right c]
    split at h
    next q => exact h
    next q =>
    split at h
    next q => rw [ih q m (by omega)]; exact ih h m (by omega)
    next q =>
      rw [ih h m (by omega)]
      cases e with
      | none => exact absurd h q
      | some T => rfl

/-- No fuel is enough for the piece. -/
def Hard (w : (ι → K) → (ι → K) → Nat → Tools K) (which : (ι → K) → (ι → K) → Nat → ι) (I : List ι) (L R : K) (F : Prog ι K) (d : Nat) (P : (ι → K) × (ι → K)) : Prop :=
  ∀ n, pieces w which I L R F n d P.1 P.2 = none

noncomputable def leftHalf (i : ι) (P : (ι → K) × (ι → K)) : (ι → K) × (ι → K) := (P.1, set P.2 i ((P.1 i + P.2 i) / 2))
noncomputable def rightHalf (i : ι) (P : (ι → K) × (ι → K)) : (ι → K) × (ι → K) := (set P.1 i ((P.1 i + P.2 i) / 2), P.2)

/-- Then the boxes don't decide it, and no fuel is enough for one of the halves. -/
theorem hard_half {d : Nat} {P : (ι → K) × (ι → K)} (h : Hard w which I L R F d P) :
    (∀ c, c = 1 ∨ c = 2 ∨ c = 3 → code (w P.1 P.2 d) I P.1 P.2 (middle P.1 P.2) L R F ≠ c) ∧
      (Hard w which I L R F (d + 1) (leftHalf (which P.1 P.2 d) P) ∨ Hard w which I L R F (d + 1) (rightHalf (which P.1 P.2 d) P)) := by
  constructor
  · intro c hc e
    have := h 0
    unfold pieces at this
    dsimp only at this
    rw [e] at this
    rcases hc with rfl | rfl | rfl <;> simp at this
  · refine Classical.byContradiction fun no => ?_
    have ⟨n1, n2⟩ := _root_.not_or.1 no
    obtain ⟨n, hn⟩ := Classical.not_forall.1 n1
    obtain ⟨m, hm⟩ := Classical.not_forall.1 n2
    obtain ⟨e, hn⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨e', hm⟩ := Option.ne_none_iff_exists'.1 hm
    have hn := pieces_more n hn (n + m) (by omega)
    have hm := pieces_more m hm (n + m) (by omega)
    have := h (n + m + 1)
    unfold pieces at this
    dsimp only [leftHalf, rightHalf] at this hn hm
    rw [hn, hm] at this
    split at this
    · cases this
    split at this
    · cases this
    split at this
    · cases this
    cases e <;> cases this

open Classical in
/-- The pieces that no fuel is enough for, one in the other. -/
noncomputable def path (w : (ι → K) → (ι → K) → Nat → Tools K) (which : (ι → K) → (ι → K) → Nat → ι) (I : List ι) (L R : K) (F : Prog ι K) (P : (ι → K) × (ι → K)) :
    Nat → (ι → K) × (ι → K)
  | 0 => P
  | d + 1 =>
    let Q := path w which I L R F P d
    if Hard w which I L R F (d + 1) (leftHalf (which Q.1 Q.2 d) Q) then leftHalf (which Q.1 Q.2 d) Q else rightHalf (which Q.1 Q.2 d) Q

theorem path_hard {P : (ι → K) × (ι → K)} (h : Hard w which I L R F 0 P) (d : Nat) : Hard w which I L R F d (path w which I L R F P d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    unfold path
    dsimp only
    split
    · assumption
    next n => exact (hard_half ih).2.resolve_left n

/-- **The search ends.** In every place of the box the question is settled: all values of F are above L, or a right one is not; and F has a value there,
whichever of its answers comes. The tools become as exact as one likes, and again and again the widest interval is the one that is cut. -/
theorem pieces_ends [Inhabited ι] {f : Functions K} (r : f.Right) (ar : Archimedean K) (ne : Nested K) (hw : ∀ A B n, (w A B n).Right f)
    (ex : ∀ A B : Nat → ι → K, Exact (fun k => w (A k) (B k) k) f) (fair : ∀ n, ∃ d, n ≤ d ∧ ∀ (A B : ι → K) (i : ι), B i - A i ≤ B (which A B d) - A (which A B d))
    (hI : Whole I) (lr : L < R) (ho : F.Ordered) {A B : ι → K} (o : ∀ i, A i ≤ B i) (safe : ∀ x, Within A B x → F.Safe f x)
    (settled : ∀ x, Within A B x → Settled f F L x) : ∃ n e, pieces w which I L R F n 0 A B = some e := by
  refine Classical.byContradiction fun no => ?_
  have h : Hard w which I L R F 0 (A, B) := fun n => by
    cases q : pieces w which I L R F n 0 A B with
    | none => rfl
    | some e => exact absurd ⟨n, e, q⟩ no
  have hp := path_hard h
  have step : ∀ k, path w which I L R F (A, B) (k + 1) = leftHalf (which (path w which I L R F (A, B) k).1 (path w which I L R F (A, B) k).2 k) (path w which I L R F (A, B) k) ∨
      path w which I L R F (A, B) (k + 1) = rightHalf (which (path w which I L R F (A, B) k).1 (path w which I L R F (A, B) k).2 k) (path w which I L R F (A, B) k) := by
    intro k
    rw [path]
    dsimp only
    split
    · exact .inl rfl
    · exact .inr rfl
  have p0 : path w which I L R F (A, B) 0 = (A, B) := rfl
  generalize path w which I L R F (A, B) = p at hp step p0
  have ord : ∀ k i, (p k).1 i ≤ (p k).2 i := by
    intro k
    induction k with
    | zero => rw [p0]; exact o
    | succ k ih =>
      intro i
      have := ih i
      rcases step k with e | e <;> rw [e] <;> simp only [leftHalf, rightHalf, set] <;> split
      all_goals first | (next q => subst q; grind) | assumption
  have inA : ∀ k i, (p k).1 i ≤ (p (k + 1)).1 i := by
    intro k i
    have := ord k i
    rcases step k with e | e <;> rw [e] <;> simp only [leftHalf, rightHalf, set]
    · exact Std.le_refl _
    · split
      next q => subst q; grind
      · exact Std.le_refl _
  have inB : ∀ k i, (p (k + 1)).2 i ≤ (p k).2 i := by
    intro k i
    have := ord k i
    rcases step k with e | e <;> rw [e] <;> simp only [leftHalf, rightHalf, set]
    · split
      next q => subst q; grind
      · exact Std.le_refl _
    · exact Std.le_refl _
  have short := widths_small ar hI (W := fun k i => (p k).2 i - (p k).1 i) (fun k i => by have := ord k i; grind) (c := fun k => which (p k).1 (p k).2 k)
    (fun k j => by
      show (p (k + 1)).2 j - (p (k + 1)).1 j = if j = which (p k).1 (p k).2 k then ((p k).2 j - (p k).1 j) / 2 else (p k).2 j - (p k).1 j
      rcases step k with e | e <;> rw [e] <;> simp only [leftHalf, rightHalf, set] <;> split
      all_goals first | (next q => subst q; grind) | rfl)
    (fun n => by obtain ⟨d, hd, q⟩ := fair n; exact ⟨d, hd, q _ _⟩)
  have pick : ∀ i, ∃ x, ∀ k, (p k).1 i ≤ x ∧ x ≤ (p k).2 i := fun i => ne (fun k => (p k).1 i) (fun k => (p k).2 i) (fun k => inA k i) (fun k => inB k i) fun k => ord k i
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice pick
  have sh : Shrinks (fun k => (p k).1) (fun k => (p k).2) (fun k => middle (p k).1 (p k).2) x := {
    a := fun i => tends_of_le (c := 1) (by grind) (short i) fun ε _ => .of fun k h => by have := hx i k; unfold Close at *; constructor <;> grind
    b := fun i => tends_of_le (c := 1) (by grind) (short i) fun ε _ => .of fun k h => by have := hx i k; unfold Close at *; constructor <;> grind
    on := fun k i => hx i k
    mid := fun k i => by have := ord k i; unfold middle; constructor <;> grind }
  have x0 : Within A B x := fun i => by have := hx i 0; rw [p0] at this; exact this
  have c := code_tends r (ex (fun k => (p k).1) fun k => (p k).2) (fun k => hw _ _ k) sh hI lr F ho (safe x x0)
  have d : Ev fun k => ∃ c, (c = 1 ∨ c = 2 ∨ c = 3) ∧ code (w (p k).1 (p k).2 k) I (p k).1 (p k).2 (middle (p k).1 (p k).2) L R F = c := by
    rcases settled x x0 with s | s
    · exact (c.1 s).imp fun k h => ⟨_, .inr h, rfl⟩
    · exact (c.2 s).imp fun k h => ⟨_, .inl h, rfl⟩
  obtain ⟨N, d⟩ := d
  obtain ⟨c, hc, e⟩ := d N (Nat.le_refl _)
  exact (hard_half (hp N)).1 c hc e

/-- What `Exact` asks for is little: that the errors, measured by the size of the number, go to 0. With b bits they are at most 2^(1-b). -/
theorem exact_of_errors {f : Functions K} {w : Nat → Tools K} {e : Nat → K} (he : Tends e 0) (hw : ∀ k, (w k).Right f)
    (dn : ∀ k x, x - e k * (1 + abs x) ≤ (w k).o.dn x) (up : ∀ k x, (w k).o.up x ≤ x + e k * (1 + abs x))
    (num : ∀ k x, x - e k * (1 + abs x) ≤ ((w k).num x).lo ∧ ((w k).num x).hi ≤ x + e k * (1 + abs x))
    (enc : ∀ k g x, g.On x → f.of g x - e k * (1 + abs (f.of g x)) ≤ ((w k).enc g x).lo ∧ ((w k).enc g x).hi ≤ f.of g x + e k * (1 + abs (f.of g x)))
    (pi : ∀ k, f.pi - e k ≤ (w k).pi.lo ∧ (w k).pi.hi ≤ f.pi + e k) : Exact w f := by
  have slack : ∀ {u : Nat → K} {y : K}, Tends u y → Tends (fun k => e k * (1 + abs (u k))) 0 := by
    intro u y h
    have q : Tends (fun k => abs (u k)) (abs y) := by
      have := (conv_absolute (a := fun k => ⟨u k, u k⟩) ⟨h, h⟩).2
      refine tends_of_ev this (.of fun k => ?_)
      unfold absolute abs neg greatest; grind
    have := tends_mul he (tends_add (tends_const 1) q)
    rwa [show 0 * (1 + abs y) = (0 : K) by grind] at this
  have between : ∀ {u v s : Nat → K} {y : K}, Tends u y → Tends s 0 → (Ev fun k => u k - s k ≤ v k ∧ v k ≤ u k + s k) → Tends v y := by
    intro u v s y h t q ε e0
    refine (((show Ev _ from h (ε / 2) (by grind)).and (t (ε / 2) (by grind))).and q).imp fun k h => ?_
    unfold Close at *; constructor <;> grind
  have both : ∀ {u s : Nat → K} {b : Nat → Box K} {y : K}, Tends u y → Tends s 0 → (Ev fun k => (b k).Has (u k) ∧ u k - s k ≤ (b k).lo ∧ (b k).hi ≤ u k + s k) → Conv b y := by
    intro u s b y h t q
    exact ⟨between h t (((show Ev _ from t 1 (by grind)).and q).imp fun k ⟨_, h, h'⟩ => by unfold Box.Has at h; constructor <;> grind),
      between h t (((show Ev _ from t 1 (by grind)).and q).imp fun k ⟨_, h, h'⟩ => by unfold Box.Has at h; constructor <;> grind)⟩
  exact {
    dn := fun {u} {_} h => between h (slack h) (.of fun k => by have a := dn k (u k); have b := (w k).o.below (u k); exact ⟨a, by grind⟩)
    up := fun {u} {_} h => between h (slack h) (.of fun k => by have a := up k (u k); have b := (w k).o.above (u k); exact ⟨by grind, a⟩)
    num := fun h => both h (slack h) (.of fun k => ⟨(hw k).num _, num k _⟩)
    enc := fun g _ _ _ _ h o => both h (slack h) (o.imp fun k o => ⟨(hw k).enc g _ o, enc k g _ o⟩)
    pi := both (tends_const _) he (.of fun k => ⟨(hw k).pi, pi k⟩) }

/-- For a function without tests it is enough that it has a value everywhere. -/
theorem formula_ends [Inhabited ι] {f : Functions K} (r : f.Right) (ar : Archimedean K) (ne : Nested K) (hw : ∀ A B n, (w A B n).Right f)
    (ex : ∀ A B : Nat → ι → K, Exact (fun k => w (A k) (B k) k) f) (fair : ∀ n, ∃ d, n ≤ d ∧ ∀ (A B : ι → K) (i : ι), B i - A i ≤ B (which A B d) - A (which A B d))
    (hI : Whole I) (lr : L < R) {t : Expr ι K} {A B : ι → K} (o : ∀ i, A i ≤ B i) (d : ∀ x, Within A B x → t.Defined f x) :
    ∃ n e, pieces w which I L R (.ret t) n 0 A B = some e :=
  pieces_ends (F := .ret t) r ar ne hw ex fair hI lr True.intro o d fun x hx => by
    by_cases h : L < t.value f x
    · exact .inl fun y hy => by rw [show y = _ from hy]; exact h
    · exact .inr ⟨_, ⟨d x hx, rfl⟩, by grind⟩
end

end
end Edoxa.Box
