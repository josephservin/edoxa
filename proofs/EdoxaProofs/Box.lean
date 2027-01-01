/-
A function on a whole interval, or of several numbers on a whole box (PLAN.md, "Whole intervals"): the intervals of edoxac/runtime/box.h, with slopes, and what
`above_on`, `above_in`, `least_on` and `least` of edoxac/lib/creals.edoxa make of them. Change both together.

Proved, for every ordered field with such functions and every program of operations and tests of its arguments (`Prog`; ι has one element for each of them):
- each operation and function holds all values for the piece, and F x - F m is the sum of r i * (x i - m i), with r i in the slope for the
  argument i (`walk_sound`);
- `everywhere` is right for all x of the box and whatever answers the tests get; at `except_at T` some answer gives a value below D + Tol, whichever argument
  is cut each time (`pieces_sound`);
- `least_in` and `least_on`: no value of F in the box is below Lo, and one in T is at most Lo + Eps, whichever argument is cut (`least_on_right`); where F nowhere
  falls when one argument grows, only the lower end of its interval is kept (`atSides_sound`); `least` and `least_over` keep the bound that `limit` asks for (`least_right`).
Assumed: ends are rounded outwards, the function at a single place is in its box (`Tools.Right`; Quick.lean and the others prove that for balls), and no root of
a number below 0 is taken, for which the library says 0 (`Roots`).
BoxEnds.lean shows that the search of `above_on` and `above_in` ends, LeastEnds.lean that the one of `least_in` does. Not shown: the digits of the arithmetic on ends;
`tests/box_test.cc` and `tests/slope_test.cc` of edoxac try these.
-/
import EdoxaProofs.PrecisePi
import EdoxaProofs.LrtComplete
namespace Edoxa.Box
open Lean.Grind Edoxa.Ball

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
open Classical

/-- The numbers from lo to hi. -/
structure Box (K : Type) where
  lo : K
  hi : K

def Box.Has [LE K] (b : Box K) (x : K) : Prop := b.lo ≤ x ∧ x ≤ b.hi

/-- How the ends are rounded: downwards and upwards, as far as it likes. -/
structure Rounding (K : Type) [LE K] where
  dn : K → K
  up : K → K
  below : ∀ x, dn x ≤ x
  above : ∀ x, x ≤ up x

variable (o : Rounding K)

/-! ### Products -/

theorem mul_le {a b c d : K} (h : a ≤ b) (k : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have := OrderedRing.mul_nonneg hb (show 0 ≤ d - c by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ b - a by grind) hc
  grind

theorem mul_self_le {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := mul_le h h (by grind) ha

/-! ### The operations -/

noncomputable def least (a b : K) : K := if a ≤ b then a else b
noncomputable def greatest (a b : K) : K := if b ≤ a then a else b

theorem least_le (a b : K) : least a b ≤ a ∧ least a b ≤ b ∧ (least a b = a ∨ least a b = b) := by unfold least; split <;> grind
theorem le_greatest (a b : K) : a ≤ greatest a b ∧ b ≤ greatest a b ∧ (greatest a b = a ∨ greatest a b = b) := by
  unfold greatest; split <;> grind

noncomputable def add (x y : Box K) : Box K := ⟨o.dn (x.lo + y.lo), o.up (x.hi + y.hi)⟩
def neg (x : Box K) : Box K := ⟨-x.hi, -x.lo⟩
noncomputable def smaller (x y : Box K) : Box K := ⟨least x.lo y.lo, least x.hi y.hi⟩
noncomputable def larger (x y : Box K) : Box K := ⟨greatest x.lo y.lo, greatest x.hi y.hi⟩
noncomputable def both (x y : Box K) : Box K := ⟨least x.lo y.lo, greatest x.hi y.hi⟩
noncomputable def common (x y : Box K) : Box K := ⟨greatest x.lo y.lo, least x.hi y.hi⟩
noncomputable def absolute (x : Box K) : Box K :=
  if 0 ≤ x.lo then x else if x.hi ≤ 0 then neg x else ⟨0, greatest (-x.lo) x.hi⟩

/-- x is nowhere below 0. -/
noncomputable def mulPos (x y : Box K) : Box K :=
  ⟨o.dn ((if 0 ≤ y.lo then x.lo else x.hi) * y.lo), o.up ((if 0 ≤ y.hi then x.hi else x.lo) * y.hi)⟩
noncomputable def mul (x y : Box K) : Box K :=
  if 0 ≤ x.lo then mulPos o x y
  else if x.hi ≤ 0 then neg (mulPos o (neg x) y)
  else if 0 ≤ y.lo then mulPos o y x
  else if y.hi ≤ 0 then neg (mulPos o (neg y) x)
  else ⟨least (o.dn (x.lo * y.hi)) (o.dn (x.hi * y.lo)), greatest (o.up (x.lo * y.lo)) (o.up (x.hi * y.hi))⟩
noncomputable def square (x : Box K) : Box K := ⟨o.dn ((absolute x).lo * (absolute x).lo), o.up ((absolute x).hi * (absolute x).hi)⟩
/-- y is above 0. -/
noncomputable def divPos (x y : Box K) : Box K :=
  ⟨o.dn (x.lo / (if 0 ≤ x.lo then y.hi else y.lo)), o.up (x.hi / (if 0 ≤ x.hi then y.lo else y.hi))⟩
noncomputable def div (x y : Box K) : Option (Box K) :=
  if y.lo ≤ 0 ∧ 0 ≤ y.hi then none else if y.lo < 0 then some (divPos o (neg x) (neg y)) else some (divPos o x y)

variable {o}

theorem add_sound {a b : K} {x y : Box K} (ha : x.Has a) (hb : y.Has b) : (add o x y).Has (a + b) := by
  have := o.below (x.lo + y.lo)
  have := o.above (x.hi + y.hi)
  simp only [Box.Has, add] at *
  constructor <;> grind

theorem neg_sound {a : K} {x : Box K} (ha : x.Has a) : (neg x).Has (-a) := by
  simp only [Box.Has, neg] at *
  constructor <;> grind

theorem neg_back {a : K} {x : Box K} (ha : (neg x).Has a) : x.Has (-a) := by
  simp only [Box.Has, neg] at *
  constructor <;> grind

theorem smaller_sound {a b : K} {x y : Box K} (ha : x.Has a) (hb : y.Has b) : (smaller x y).Has (least a b) := by
  have := least_le x.lo y.lo
  have := least_le x.hi y.hi
  have := least_le a b
  simp only [Box.Has, smaller] at *
  constructor <;> grind

theorem larger_sound {a b : K} {x y : Box K} (ha : x.Has a) (hb : y.Has b) : (larger x y).Has (greatest a b) := by
  have := le_greatest x.lo y.lo
  have := le_greatest x.hi y.hi
  have := le_greatest a b
  simp only [Box.Has, larger] at *
  constructor <;> grind

theorem both_left {a : K} {x y : Box K} (ha : x.Has a) : (both x y).Has a := by
  have := least_le x.lo y.lo
  have := le_greatest x.hi y.hi
  simp only [Box.Has, both] at *
  constructor <;> grind
theorem both_right {a : K} {x y : Box K} (ha : y.Has a) : (both x y).Has a := by
  have := least_le x.lo y.lo
  have := le_greatest x.hi y.hi
  simp only [Box.Has, both] at *
  constructor <;> grind
/-- What lies between two numbers in a box lies in the box. -/
theorem has_between {a b c : K} {x : Box K} (ha : x.Has a) (hb : x.Has b) (h : a ≤ c ∧ c ≤ b ∨ b ≤ c ∧ c ≤ a) : x.Has c := by
  simp only [Box.Has] at *
  constructor <;> grind

theorem common_sound {a : K} {x y : Box K} (ha : x.Has a) (hb : y.Has a) : (common x y).Has a := by
  have := le_greatest x.lo y.lo
  have := least_le x.hi y.hi
  simp only [Box.Has, common] at *
  constructor <;> grind

noncomputable def abs (x : K) : K := if 0 ≤ x then x else -x

theorem absolute_sound {a : K} {x : Box K} (ha : x.Has a) : (absolute x).Has (abs a) ∧ 0 ≤ (absolute x).lo := by
  have := le_greatest (-x.lo) x.hi
  have e : abs a = a ∧ 0 ≤ a ∨ abs a = -a ∧ a ≤ 0 := by unfold abs; split <;> grind
  unfold absolute
  simp only [Box.Has] at *
  split
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
  split
  · simp only [neg]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind

theorem mulPos_sound {a b : K} {x y : Box K} (p : 0 ≤ x.lo) (ha : x.Has a) (hb : y.Has b) : (mulPos o x y).Has (a * b) := by
  have l := o.below ((if 0 ≤ y.lo then x.lo else x.hi) * y.lo)
  have u := o.above ((if 0 ≤ y.hi then x.hi else x.lo) * y.hi)
  simp only [Box.Has, mulPos] at *
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  constructor
  · refine Std.le_trans l ?_
    split
    · exact mul_le a1 b1 (by grind) (by assumption)
    · have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ -y.lo by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ b - y.lo by grind)
      grind
  · refine Std.le_trans ?_ u
    split
    · have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ y.hi by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ y.hi - b by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ -y.hi by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ y.hi - b by grind)
      grind

theorem mul_sound {a b : K} {x y : Box K} (ha : x.Has a) (hb : y.Has b) : (mul o x y).Has (a * b) := by
  unfold mul
  split
  · exact mulPos_sound (by assumption) ha hb
  split
  · have := neg_sound (mulPos_sound (o := o) (show 0 ≤ (neg x).lo by simp only [neg]; grind) (neg_sound ha) hb)
    rwa [show -(-a * b) = a * b by grind] at this
  split
  · have := mulPos_sound (o := o) (by assumption) hb ha
    rwa [show b * a = a * b by grind] at this
  split
  · have := neg_sound (mulPos_sound (o := o) (show 0 ≤ (neg y).lo by simp only [neg]; grind) (neg_sound hb) ha)
    rwa [show -(-b * a) = a * b by grind] at this
  · have l1 := o.below (x.lo * y.hi)
    have l2 := o.below (x.hi * y.lo)
    have u1 := o.above (x.lo * y.lo)
    have u2 := o.above (x.hi * y.hi)
    have l := least_le (o.dn (x.lo * y.hi)) (o.dn (x.hi * y.lo))
    have u := le_greatest (o.up (x.lo * y.lo)) (o.up (x.hi * y.hi))
    simp only [Box.Has] at *
    have m1 := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ b - y.lo by grind)
    have m2 := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ y.hi - b by grind)
    have m3 := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ b - y.lo by grind)
    have m4 := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ y.hi - b by grind)
    rcases Std.le_total (a := 0) (b := a) with s | s <;> constructor
    · have := OrderedRing.mul_nonneg s (show 0 ≤ b - y.lo by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ -y.lo by grind)
      grind
    · have := OrderedRing.mul_nonneg s (show 0 ≤ y.hi - b by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ y.hi by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ y.hi - b by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ y.hi by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ b - y.lo by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ -y.lo by grind)
      grind

theorem square_sound {a : K} {x : Box K} (ha : x.Has a) : (square o x).Has (a * a) := by
  obtain ⟨⟨h1, h2⟩, p⟩ := absolute_sound ha
  have l := o.below ((absolute x).lo * (absolute x).lo)
  have u := o.above ((absolute x).hi * (absolute x).hi)
  have e : abs a * abs a = a * a := by unfold abs; split <;> grind
  have m1 := mul_self_le p h1
  have m2 := mul_self_le (show 0 ≤ abs a by grind) h2
  rw [e] at m1 m2
  exact ⟨Std.le_trans l m1, Std.le_trans m2 u⟩

theorem div_le_div {a b : K} {q : K} (hq : 0 < q) (h : a * q ≤ b) : a ≤ b / q := by
  apply le_of_mul hq
  rw [Field.div_mul_cancel (by grind)]
  exact h
theorem div_le' {a b : K} {q : K} (hq : 0 < q) (h : b ≤ a * q) : b / q ≤ a := by
  apply le_of_mul hq
  rw [Field.div_mul_cancel (by grind)]
  exact h

theorem divPos_sound {a b : K} {x y : Box K} (p : 0 < y.lo) (ha : x.Has a) (hb : y.Has b) : (divPos o x y).Has (a / b) := by
  have l := o.below (x.lo / (if 0 ≤ x.lo then y.hi else y.lo))
  have u := o.above (x.hi / (if 0 ≤ x.hi then y.lo else y.hi))
  simp only [Box.Has, divPos] at *
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have b0 : 0 < b := by grind
  have quot : ∀ {s t r : K}, 0 < t → 0 < r → s * r ≤ a * t → s / t ≤ a / r := by
    intro s t r ht hr h
    apply div_le' ht
    have : a / r * t = a * t / r := by grind
    rw [this]
    exact div_le_div hr h
  have quot' : ∀ {s t r : K}, 0 < t → 0 < r → a * t ≤ s * r → a / r ≤ s / t := by
    intro s t r ht hr h
    apply div_le' hr
    have : s / t * r = s * r / t := by grind
    rw [this]
    exact div_le_div ht h
  constructor
  · refine Std.le_trans l (quot (by split <;> grind) b0 ?_)
    split
    · have := OrderedRing.mul_nonneg (show 0 ≤ x.lo by grind) (show 0 ≤ y.hi - b by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ y.hi by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -x.lo by grind) (show 0 ≤ b - y.lo by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ a - x.lo by grind) (show 0 ≤ y.lo by grind)
      grind
  · refine Std.le_trans (quot' (by split <;> grind) b0 ?_) u
    split
    · have := OrderedRing.mul_nonneg (show 0 ≤ x.hi by grind) (show 0 ≤ b - y.lo by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ y.lo by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -x.hi by grind) (show 0 ≤ y.hi - b by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ x.hi - a by grind) (show 0 ≤ y.hi by grind)
      grind

theorem div_sound {a b : K} {x y z : Box K} (ha : x.Has a) (hb : y.Has b) (h : div o x y = some z) : z.Has (a / b) ∧ b ≠ 0 := by
  unfold div at h
  split at h
  · cases h
  split at h <;> cases h
  · have := divPos_sound (o := o) (show 0 < (neg y).lo by simp only [neg]; grind) (neg_sound ha) (neg_sound hb)
    have b0 : b ≠ 0 := by simp only [Box.Has] at hb; grind
    exact ⟨by rwa [show -a / -b = a / b by grind] at this, b0⟩
  · have p : 0 < y.lo := by simp only [Box.Has] at hb; grind
    exact ⟨divPos_sound p ha hb, by simp only [Box.Has] at hb; grind⟩

/-! ### Slopes of the functions between two places

There is no mean value theorem in an ordered field, and none is needed: each of them has an argument of its own. -/

/-- f a - f b is r (a - b) for an r in the box s. -/
def Steep (s : Box K) (p q d : K) : Prop := ∃ r, s.Has r ∧ p - q = r * d

theorem steep_same {s : Box K} {p d r : K} (h : s.Has r) (e : d = 0) : Steep s p p d := ⟨r, h, by grind⟩

/-- Enough to show for a > b. -/
theorem steep_of {s : Box K} {p q a b : K} (ne : a ≠ b) (l : b < a → s.lo * (a - b) ≤ p - q ∧ p - q ≤ s.hi * (a - b))
    (u : a < b → s.lo * (b - a) ≤ q - p ∧ q - p ≤ s.hi * (b - a)) : Steep s p q (a - b) := by
  refine ⟨(p - q) / (a - b), ?_, by rw [Field.div_mul_cancel (by grind)]⟩
  rcases Std.le_total (a := a) (b := b) with h | h
  · have := u (by grind)
    rw [show (p - q) / (a - b) = (q - p) / (b - a) by grind]
    exact ⟨div_le_div (by grind) this.1, div_le' (by grind) this.2⟩
  · have := l (by grind)
    exact ⟨div_le_div (by grind) this.1, div_le' (by grind) this.2⟩

theorem exp_up {e : K → K} (he : IsExp e) (ar : Archimedean K) (a b : K) : e b * (a - b) ≤ e a - e b := by
  have h := exp_ge he ar (a - b)
  have k := he.add b (a - b)
  rw [show b + (a - b) = a by grind] at k
  have := OrderedRing.mul_nonneg (Std.le_of_lt (exp_pos he b)) (show 0 ≤ e (a - b) - (1 + (a - b)) by grind)
  grind

theorem exp_le {e : K → K} (he : IsExp e) (ar : Archimedean K) {x y : K} (h : x ≤ y) : e x ≤ e y := by
  rcases Std.le_total (a := y) (b := x) with k | k
  · rw [show x = y by grind]; grind
  · by_cases c : x = y
    · rw [c]; grind
    · exact Std.le_of_lt (exp_grows he ar (by grind))

/-- v holds the values in both places. -/
theorem exp_steep {e : K → K} (he : IsExp e) (ar : Archimedean K) {v : Box K} {a b : K} (ha : v.Has (e a)) (hb : v.Has (e b)) :
    Steep v (e a) (e b) (a - b) := by
  by_cases c : a = b
  · rw [c]; exact steep_same hb (by grind)
  have main : ∀ {a b : K}, v.Has (e a) → v.Has (e b) → b < a → v.lo * (a - b) ≤ e a - e b ∧ e a - e b ≤ v.hi * (a - b) := by
    intro a b ha hb h
    have h1 := exp_up he ar a b
    have h2 := exp_up he ar b a
    simp only [Box.Has] at ha hb
    have := OrderedRing.mul_nonneg (show 0 ≤ e b - v.lo by grind) (show 0 ≤ a - b by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ v.hi - e a by grind) (show 0 ≤ a - b by grind)
    constructor <;> grind
  exact steep_of c (main ha hb) (main hb ha)

/-- Here the slope is 1 / t for a t in the box of the arguments. -/
theorem log_steep {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {v : Box K} {a b : K} (a0 : 0 < a) (b0 : 0 < b)
    (ha : v.Has a) (hb : v.Has b) : ∃ t, v.Has t ∧ 0 < t ∧ ln a - ln b = (a - b) / t := by
  by_cases c : ln a = ln b
  · refine ⟨a, ha, a0, ?_⟩
    have := hl a a0
    have := hl b b0
    have : a = b := by grind
    rw [this]; grind
  have hull : (⟨least a b, greatest a b⟩ : Box K).Has a ∧ (⟨least a b, greatest a b⟩ : Box K).Has b := by
    have := least_le a b
    have := le_greatest a b
    simp only [Box.Has]
    constructor <;> constructor <;> grind
  obtain ⟨t, ht, q⟩ := exp_steep he ar (v := ⟨least a b, greatest a b⟩) (a := ln a) (b := ln b) (by rw [hl a a0]; exact hull.1)
    (by rw [hl b b0]; exact hull.2)
  rw [hl a a0, hl b b0] at q
  have l := least_le a b
  have u := le_greatest a b
  simp only [Box.Has] at ht ha hb
  have t0 : 0 < t := by grind
  refine ⟨t, by simp only [Box.Has]; constructor <;> grind, t0, ?_⟩
  rw [q]; grind

theorem sqrt_steep {a b p q : K} (pa : p * p = a) (qb : q * q = b) (h : p + q ≠ 0) : p - q = (a - b) / (p + q) := by
  rw [← pa, ← qb]; grind

/-- 1 + t^2 for a t between a and b. -/
theorem arctan_steep {sn cs at' : K → K} (h : IsTrig sn cs) (ha : IsArctan sn cs at') {w : Box K} {a b : K}
    (sq : ∀ t, (a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a) → w.Has (t * t)) (w0 : 0 ≤ w.lo) :
    ∃ t, w.Has t ∧ at' a - at' b = (a - b) / (1 + t) := by
  have main : ∀ {a b : K}, b < a → (∀ t, b ≤ t ∧ t ≤ a → w.Has (t * t)) →
      (1 + w.lo) * (at' a - at' b) ≤ a - b ∧ a - b ≤ (1 + w.hi) * (at' a - at' b) ∧ at' b < at' a := by
    intro a b o sq
    have ca := ha.pos a
    have cb := ha.pos b
    have ta := ha.tan a
    have tb := ha.tan b
    have pa := squares h (at' a)
    have pb := squares h (at' b)
    have a1 := ha.low a
    have a2 := ha.high a
    have b1 := ha.low b
    have b2 := ha.high b
    have wa := sq a (by grind)
    have wb := sq b (by grind)
    -- the order of the angles
    have up : at' b < at' a := by
      apply Classical.byContradiction
      intro n
      have := arctan_up h ha (x := a) (y := b) (by grind)
      grind
    have near := arctan_up h ha (Std.le_of_lt up)
    have sD : sn (at' a - at' b) = (a - b) * (cs (at' a) * cs (at' b)) := by
      rw [show at' a - at' b = at' a + -at' b by grind, h.addS, h.odd, h.even]; grind
    have cD : cs (at' a - at' b) = (1 + a * b) * (cs (at' a) * cs (at' b)) := by
      rw [show at' a - at' b = at' a + -at' b by grind, h.addC, h.odd, h.even]; grind
    have P := mul_pos ca cb
    generalize hD : at' a - at' b = D at *
    generalize cs (at' a) = A at *
    generalize cs (at' b) = B at *
    generalize sn (at' a) = S at *
    generalize sn (at' b) = T at *
    have D0 : 0 < D := by grind
    have eA : (1 + a * a) * (A * A) = 1 := by grind
    have eB : (1 + b * b) * (B * B) = 1 := by grind
    simp only [Box.Has] at wa wb
    refine ⟨?_, ?_, up⟩
    · -- (1 + w.lo) D <= a - b
      by_cases s : 0 ≤ a * b
      · -- a b is no smaller than the smaller of both squares
        have g : w.lo ≤ a * b := by
          rcases Std.le_total (a := 0) (b := b) with b0 | b0
          · have := OrderedRing.mul_nonneg b0 (show 0 ≤ a - b by grind); grind
          · by_cases a0 : a ≤ 0
            · have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ a - b by grind); grind
            · have z := sq 0 (by grind)
              simp only [Box.Has] at z
              grind
        -- D <= 2, for cos D > 0; then D cos D <= sin D
        have D2 : D * ((1 + a * b) * (A * B)) ≤ (a - b) * (A * B) := by
          by_cases d2 : D ≤ 2
          · have := below_tangent h (Std.le_of_lt D0) d2
            rw [sD, cD] at this; exact this
          · have := turned_away h (y := D) (by grind) (by grind)
            have := mul_pos (show 0 < 1 + a * b by grind) P
            grind
        have D3 : D * (1 + a * b) ≤ a - b := by
          apply le_of_mul P; grind
        have := OrderedRing.mul_nonneg (Std.le_of_lt D0) (show 0 ≤ a * b - w.lo by grind)
        grind
      · -- 0 lies between
        have z := sq 0 (by
          constructor
          · apply Classical.byContradiction; intro n
            have := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ a by grind); grind
          · apply Classical.byContradiction; intro n
            have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -a by grind); grind)
        simp only [Box.Has] at z
        have : w.lo = 0 := by grind
        rw [this]; grind
    · -- a - b = sin D / (A B) <= D / (A B), and 1 / (A B) <= 1 + w.hi
      have s1 : sn D ≤ D := by
        by_cases d1 : D ≤ 1
        · exact (sin_small h (Std.le_of_lt D0) d1).2
        · have := (unit_bound (x := sn D) (by have := squares h D; have := square_nonneg (cs D); grind)).2
          grind
      have big : 1 ≤ (1 + w.hi) * (A * B) := by
        apply Classical.byContradiction
        intro n
        have m0 : 0 ≤ (1 + w.hi) * (A * B) := OrderedRing.mul_nonneg (by have := square_nonneg a; grind) (Std.le_of_lt P)
        have lt : (1 + w.hi) * (A * B) * ((1 + w.hi) * (A * B)) < 1 := by
          have := mul_pos (show 0 < 1 - (1 + w.hi) * (A * B) by grind) (show 0 < 1 + (1 + w.hi) * (A * B) by grind)
          grind
        have g := mul_le (show 1 + a * a ≤ 1 + w.hi by grind) (show 1 + b * b ≤ 1 + w.hi by grind)
          (by have := square_nonneg a; grind) (by have := square_nonneg b; grind)
        have := OrderedRing.mul_nonneg (show 0 ≤ (1 + w.hi) * (1 + w.hi) - (1 + a * a) * (1 + b * b) by grind)
          (OrderedRing.mul_nonneg (square_nonneg A) (square_nonneg B))
        have e : (1 + a * a) * (1 + b * b) * (A * A * (B * B)) = 1 := by
          rw [show (1 + a * a) * (1 + b * b) * (A * A * (B * B)) = (1 + a * a) * (A * A) * ((1 + b * b) * (B * B)) by grind, eA, eB]; grind
        grind
      apply le_of_mul P
      rw [← sD]
      have := OrderedRing.mul_nonneg (Std.le_of_lt D0) (show 0 ≤ (1 + w.hi) * (A * B) - 1 by grind)
      grind
  have fin : ∀ {a b : K}, b < a → (1 + w.lo) * (at' a - at' b) ≤ a - b ∧ a - b ≤ (1 + w.hi) * (at' a - at' b) ∧ at' b < at' a →
      ∃ t, w.Has t ∧ at' a - at' b = (a - b) / (1 + t) := by
    intro a b o ⟨l, u, up⟩
    refine ⟨(a - b) / (at' a - at' b) - 1, ⟨?_, ?_⟩, ?_⟩
    · have := div_le_div (q := at' a - at' b) (by grind) l; grind
    · have := div_le' (q := at' a - at' b) (by grind) u; grind
    · grind
  rcases Std.le_total (a := a) (b := b) with c | c
  · by_cases e : a = b
    · refine ⟨a * a, sq a (by grind), ?_⟩
      rw [e]; grind
    · obtain ⟨t, ht, q⟩ := fin (show a < b by grind) (main (show a < b by grind) (fun t h => sq t (.inl h)))
      exact ⟨t, ht, by grind⟩
  · by_cases e : a = b
    · refine ⟨a * a, sq a (by grind), ?_⟩
      rw [e]; grind
    · exact fin (show b < a by grind) (main (show b < a by grind) (fun t h => sq t (.inr h)))

/-! Sine and cosine: f is one of them, and g its derivative. The distance is halved until the error of a straight line is as small as one likes. -/

/-- 2^n steps of the length 2 d. -/
theorem steps {sn cs f g : K → K} (h : IsTrig sn cs) (id : ∀ m d, f (m + d) - f (m - d) = 2 * (g m * sn d)) (g1 : ∀ x, -1 ≤ g x)
    {c d : K} (d0 : 0 ≤ d) (d1 : d ≤ 1) (n : Nat) :
    ∀ b, (∀ t, b ≤ t → t ≤ b + 2 ^ n * (2 * d) → g t ≤ c) →
      f (b + 2 ^ n * (2 * d)) - f b ≤ c * (2 ^ n * (2 * d)) + 2 ^ n * (2 * d * (d * d) / 3) := by
  induction n with
  | zero =>
    intro b hc
    rw [Semiring.pow_zero] at *
    have e := id (b + d) d
    rw [show b + d + d = b + 1 * (2 * d) by grind, show b + d - d = b by grind] at e
    have q := hc (b + d) (by grind) (by grind)
    have l := g1 (b + d)
    have s1 := sin_least h d0 d1
    have s2 := (sin_small h d0 d1).2
    rw [e]
    generalize g (b + d) = G at *
    have C := OrderedRing.mul_nonneg d0 (square_nonneg d)
    have := OrderedRing.mul_nonneg (show 0 ≤ c - G by grind) d0
    rcases Std.le_total (a := 0) (b := G) with s | s
    · have := OrderedRing.mul_nonneg s (show 0 ≤ d - sn d by grind)
      grind
    · have := OrderedRing.mul_nonneg (show 0 ≤ -G by grind) (show 0 ≤ sn d - (d - d * (d * d) / 3) by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ 1 + G by grind) C
      grind
  | succ n ih =>
    intro b hc
    have p := pow_pos (K := K) n
    have L := OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0 ≤ 2 * d by grind)
    rw [Semiring.pow_succ] at *
    have a1 := ih b (fun t l u => hc t l (by grind))
    have a2 := ih (b + 2 ^ n * (2 * d)) (fun t l u => hc t (by grind) (by grind))
    rw [show b + 2 ^ n * (2 * d) + 2 ^ n * (2 * d) = b + 2 ^ n * 2 * (2 * d) by grind] at a2
    grind

theorem rise_le {sn cs f g : K → K} (h : IsTrig sn cs) (ar : Archimedean K) (id : ∀ m d, f (m + d) - f (m - d) = 2 * (g m * sn d))
    (g1 : ∀ x, -1 ≤ g x) {a b c : K} (o : b ≤ a) (hc : ∀ t, b ≤ t → t ≤ a → g t ≤ c) : f a - f b ≤ c * (a - b) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨L, hL⟩ : ∃ L, L = a - b := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = f a - f b - c * (a - b) := ⟨_, rfl⟩
  have z0 : 0 < z := by grind
  have L0 : 0 ≤ L := by grind
  have q0 : 0 ≤ L * L / z := div_le_div z0 (by have := square_nonneg L; grind)
  obtain ⟨k, hk⟩ := ar (L + L * L / z)
  have p := pow_pos (K := K) k
  obtain ⟨d, hd⟩ : ∃ d, d = L / (2 ^ k * 2) := ⟨_, rfl⟩
  have e : 2 ^ k * (2 * d) = L := by rw [hd]; grind
  have d0 : 0 ≤ d := by rw [hd]; exact div_le_div (by grind) (by grind)
  have d1 : d ≤ 1 := by rw [hd]; exact div_le' (by grind) (by grind)
  have s := steps h id g1 d0 d1 k b (fun t l u => hc t l (by rw [e] at u; grind))
  rw [e, show b + L = a by grind] at s
  -- the error is L d d / 3 <= L d / 3 < z
  have r : (2 ^ k : K) * (2 * d * (d * d) / 3) = L * (d * d) / 3 := by rw [← e]; grind
  have m1 := OrderedRing.mul_nonneg L0 (OrderedRing.mul_nonneg d0 (show 0 ≤ 1 - d by grind))
  have big : L * L ≤ z * 2 ^ k := by
    have : L * L / z ≤ 2 ^ k := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this (Std.le_of_lt z0)
    rwa [show z * (L * L / z) = L * L by grind] at this
  have : L * d ≤ z := by
    have q : L * d = L * L / (2 ^ k * 2) := by rw [hd]; grind
    rw [q]
    have := mul_pos z0 p
    exact div_le' (by grind) (by grind)
  grind

/-- w holds the derivative everywhere between the places. -/
theorem wave_steep {sn cs f g : K → K} (h : IsTrig sn cs) (ar : Archimedean K) (id : ∀ m d, f (m + d) - f (m - d) = 2 * (g m * sn d))
    (g1 : ∀ x, -1 ≤ g x ∧ g x ≤ 1) {w : Box K} {a b : K} (hw : ∀ t, (a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a) → w.Has (g t)) :
    Steep w (f a) (f b) (a - b) := by
  by_cases c : a = b
  · have := hw a (by grind)
    rw [c] at this ⊢; exact steep_same this (by grind)
  have main : ∀ {a b : K}, b ≤ a → (∀ t, b ≤ t ∧ t ≤ a → w.Has (g t)) → w.lo * (a - b) ≤ f a - f b ∧ f a - f b ≤ w.hi * (a - b) := by
    intro a b o hw
    have u := rise_le h ar id (fun x => (g1 x).1) o (fun t l u => (hw t ⟨l, u⟩).2)
    have l := rise_le (f := fun x => -f x) (g := fun x => -g x) (c := -w.lo) h ar (fun m d => by have := id m d; grind)
      (fun x => by have := (g1 x).2; grind) o (fun t l u => by have := (hw t ⟨l, u⟩).1; grind)
    constructor <;> grind
  exact steep_of c (fun o => main (Std.le_of_lt o) (fun t u => hw t (.inr u))) (fun o => main (Std.le_of_lt o) (fun t u => hw t (.inl u)))

theorem trig_unit {sn cs : K → K} (h : IsTrig sn cs) (x : K) : (-1 ≤ sn x ∧ sn x ≤ 1) ∧ (-1 ≤ cs x ∧ cs x ≤ 1) := by
  have := squares h x
  have := square_nonneg (sn x)
  have := square_nonneg (cs x)
  exact ⟨unit_bound (by grind), unit_bound (by grind)⟩

theorem sin_steep {sn cs : K → K} (h : IsTrig sn cs) (ar : Archimedean K) {w : Box K} {a b : K}
    (hw : ∀ t, (a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a) → w.Has (cs t)) : Steep w (sn a) (sn b) (a - b) :=
  wave_steep h ar (fun m d => by rw [show m - d = m + -d by grind, h.addS, h.addS, h.odd, h.even]; grind) (fun x => (trig_unit h x).2) hw

theorem cos_steep {sn cs : K → K} (h : IsTrig sn cs) (ar : Archimedean K) {w : Box K} {a b : K}
    (hw : ∀ t, (a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a) → w.Has (sn t)) : Steep (neg w) (cs a) (cs b) (a - b) :=
  wave_steep (g := fun x => -sn x) h ar (fun m d => by rw [show m - d = m + -d by grind, h.addC, h.addC, h.odd, h.even]; grind)
    (fun x => by have := (trig_unit h x).1; constructor <;> grind) (fun t u => neg_sound (hw t u))

/-! ### The boxes of the functions

`enc a` is the box that comes from computing f a; that it holds f a is proved for the balls in the other files. -/

/-- The greatest whole number that is not above x. -/
structure Floor (fl : K → Int) : Prop where
  le : ∀ x, ((fl x : Int) : K) ≤ x
  lt : ∀ x, x < ((fl x : Int) : K) + 1

theorem floor_ge {fl : K → Int} (hf : Floor fl) {x : K} {k : Int} (h : (k : K) ≤ x) : k ≤ fl x := by
  apply Classical.byContradiction
  intro n
  have := le_cast (K := K) (show fl x + 1 ≤ k by omega)
  rw [Ring.intCast_add, Ring.intCast_one] at this
  have := hf.lt x
  grind

def rising (enc : K → Box K) (x : Box K) : Box K := ⟨(enc x.lo).lo, (enc x.hi).hi⟩

theorem rising_sound {f : K → K} {enc : K → Box K} {x : Box K} {a : K} (e1 : (enc x.lo).Has (f x.lo)) (e2 : (enc x.hi).Has (f x.hi))
    (m1 : f x.lo ≤ f a) (m2 : f a ≤ f x.hi) : (rising enc x).Has (f a) := ⟨Std.le_trans e1.1 m1, Std.le_trans m2 e2.2⟩

/-- (-1)^k. -/
def par (k : Int) : K := if k % 2 = 0 then 1 else -1

theorem par_succ (k : Int) : par (k + 1) = -(par k : K) := by
  unfold par; split <;> split <;> (try omega) <;> grind

/-- k half turns on. -/
theorem turned {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) (x : K) (k : Int) :
    cs (x + (k : K) * p) = par k * cs x ∧ sn (x + (k : K) * p) = par k * sn x := by
  have up : ∀ y, cs (y + p) = -cs y ∧ sn (y + p) = -sn y := by
    intro y
    rw [h.addC, h.addS, hp.sin, cos_pi h hp]; constructor <;> grind
  have nat : ∀ (n : Nat) (k : Int), k = n ∨ k = -n → cs (x + (k : K) * p) = par k * cs x ∧ sn (x + (k : K) * p) = par k * sn x := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [show k = 0 by omega, Ring.intCast_zero, show x + 0 * p = x by grind]; simp only [par]; constructor <;> grind
    | succ n ih =>
      intro k hk
      rcases hk with hk | hk
      · have i := ih n (.inl rfl)
        rw [show k = (n : Int) + 1 by omega, Ring.intCast_add, Ring.intCast_one,
          show x + (((n : Int) : K) + 1) * p = x + ((n : Int) : K) * p + p by grind, (up _).1, (up _).2, i.1, i.2, par_succ]
        constructor <;> grind
      · have i := ih (-n) (.inr rfl)
        have u := up (x + (k : K) * p)
        have e := par_succ (K := K) k
        rw [show k + 1 = -(n : Int) by omega] at e
        rw [show x + (k : K) * p + p = x + ((-(n : Int) : Int) : K) * p by
          rw [show (-(n : Int)) = k + 1 by omega, Ring.intCast_add, Ring.intCast_one]; grind, i.1, i.2, e] at u
        constructor <;> grind
  exact nat k.natAbs k (by omega)

/-- The cosine falls over the whole half turn. -/
theorem falls {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) {x y : K} (l : 0 ≤ x) (m : x ≤ y) (u : y ≤ p) : cs y ≤ cs x := by
  have pos : ∀ t, 0 ≤ t → t ≤ p → 0 ≤ sn t := by
    intro t l u
    by_cases c : t ≤ 2
    · exact sin_nonneg h l c
    · have := sin_nonneg h (y := p + -t) (by grind) (by have := hp.high; grind)
      rwa [(from_pi h hp t).1] at this
  have e : cs x - cs y = 2 * (sn ((x + y) / 2) * sn ((y - x) / 2)) := by
    have a := h.addC ((x + y) / 2) ((y - x) / 2)
    have b := h.addC ((x + y) / 2) (-((y - x) / 2))
    rw [h.odd, h.even] at b
    rw [show (x + y) / 2 + (y - x) / 2 = y by grind] at a
    rw [show (x + y) / 2 + -((y - x) / 2) = x by grind] at b
    grind
  have := OrderedRing.mul_nonneg (pos ((x + y) / 2) (by grind) (by grind)) (pos ((y - x) / 2) (by grind) (by grind))
  grind

/-- Between two multiples of pi. -/
theorem falls_at {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) {x y : K} {k : Int} (l : (k : K) * p ≤ x) (m : x ≤ y)
    (u : y ≤ (k : K) * p + p) : par k * cs y ≤ par k * cs x := by
  have a := falls h hp (x := x - (k : K) * p) (y := y - (k : K) * p) (by grind) (by grind) (by grind)
  have b := (turned h hp (x - (k : K) * p) k).1
  have c := (turned h hp (y - (k : K) * p) k).1
  rw [show x - (k : K) * p + (k : K) * p = x by grind] at b
  rw [show y - (k : K) * p + (k : K) * p = y by grind] at c
  rw [b, c]
  have : par k = (1 : K) ∨ par k = (-1 : K) := by unfold par; split <;> simp
  rcases this with e | e <;> rw [e] <;> grind

/-- from .. to are the multiples of pi, or for the sine those and a quarter turn more, that may lie in x. a and b are the boxes at its ends. -/
noncomputable def wave (a b : Box K) (from' to : Int) : Box K :=
  if from' < to then ⟨-1, 1⟩
  else
    let z := both a b
    let z := if from' = to then (if to % 2 = 0 then ⟨z.lo, 1⟩ else ⟨-1, z.hi⟩) else z
    common z ⟨-1, 1⟩

theorem cos_sound {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) {fl : K → Int} (hf : Floor fl) {x a b : Box K} {from' to : Int}
    (all : ∀ k : Int, x.lo ≤ (k : K) * p → (k : K) * p ≤ x.hi → from' ≤ k ∧ k ≤ to) (ha : a.Has (cs x.lo)) (hb : b.Has (cs x.hi))
    {t : K} (ht : x.Has t) : (wave a b from' to).Has (cs t) := by
  have un := (trig_unit h t).2
  have p0 : 0 < p := by have := hp.low; grind
  have L : (both a b).Has (cs x.lo) := both_left ha
  have R : (both a b).Has (cs x.hi) := both_right hb
  obtain ⟨t1, t2⟩ := ht
  unfold wave
  split
  · exact un
  next one =>
  refine common_sound ?_ un
  -- the multiple below x.lo
  obtain ⟨k, hk⟩ : ∃ k, k = fl (x.lo / p) := ⟨_, rfl⟩
  have k1 : (k : K) * p ≤ x.lo := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (hf.le (x.lo / p)) (Std.le_of_lt p0)
    rw [Field.div_mul_cancel (by grind)] at this; rw [hk]; exact this
  have k2 : x.lo < (k : K) * p + p := by
    have := mul_pos (show 0 < ((fl (x.lo / p) : Int) : K) + 1 - x.lo / p by have := hf.lt (x.lo / p); grind) p0
    have e : x.lo / p * p = x.lo := Field.div_mul_cancel (by grind)
    rw [hk]; grind
  have sg : ∀ j : Int, par j = (1 : K) ∨ par j = (-1 : K) := by intro j; unfold par; split <;> simp
  by_cases c : x.hi < (k : K) * p + p
  · -- no multiple in between: the cosine falls or rises all the way
    have f1 := falls_at h hp k1 t1 (by grind)
    have f2 := falls_at h hp (k := k) (by grind) t2 (by grind)
    have B : (both a b).Has (cs t) := by
      rcases sg k with e | e <;> rw [e] at f1 f2
      · exact has_between L R (.inr ⟨by grind, by grind⟩)
      · exact has_between L R (.inl ⟨by grind, by grind⟩)
    simp only [Box.Has] at B
    split
    · split <;> exact ⟨by grind, by grind⟩
    · exact B
  · -- the multiple k + 1, and only this one
    have cast : ∀ j : Int, ((j + 1 : Int) : K) = (j : K) + 1 := fun j => by rw [Ring.intCast_add, Ring.intCast_one]
    have i1 := all (k + 1) (by rw [cast]; grind) (by rw [cast]; grind)
    have e1 : from' = to := by omega
    have e2 : to = k + 1 := by omega
    have far : x.hi < (k : K) * p + p + p := by
      apply Classical.byContradiction
      intro n
      have := all (k + 1 + 1) (by rw [cast, cast]; grind) (by rw [cast, cast]; grind)
      omega
    have low : par k * cs t ≤ par k * cs x.lo ∨ par k * cs t ≤ par k * cs x.hi := by
      rcases Std.le_total (a := t) (b := (k : K) * p + p) with s | s
      · exact .inl (falls_at h hp k1 t1 s)
      · have := falls_at h hp (k := k + 1) (x := t) (y := x.hi) (by rw [cast]; grind) t2 (by rw [cast]; grind)
        rw [par_succ] at this
        exact .inr (by grind)
    rw [ite_eq_left e1]
    simp only [Box.Has] at L R
    have pk : par (k + 1) = -(par k : K) := par_succ k
    rw [← e2] at pk
    unfold par at pk low
    split
    next ev =>
      rw [ev] at pk
      simp only [ite_true] at pk
      constructor <;> dsimp only <;> rcases sg k with e | e <;> unfold par at e <;> rw [e] at pk low <;> rcases low with low | low <;> grind
    next od =>
      simp only [od, ite_false] at pk
      constructor <;> dsimp only <;> rcases sg k with e | e <;> unfold par at e <;> rw [e] at pk low <;> rcases low with low | low <;> grind

/-- As in `wave` of box.h: the multiples of pi from the box x / pi; for the sine a quarter turn is taken off. -/
noncomputable def turns (o : Rounding K) (fl : K → Int) (sine : Bool) (x pi : Box K) : Option (Int × Int) :=
  (div o x pi).map fun t =>
    let t := if sine then add o t ⟨-(1 / 2), -(1 / 2)⟩ else t
    (-fl (-t.lo), fl t.hi)

theorem turns_sound {fl : K → Int} (hf : Floor fl) {sine : Bool} {x pi : Box K} {p : K} (hp : pi.Has p) {u v : Int}
    (e : turns o fl sine x pi = some (u, v)) {k : Int} {t : K} (ht : x.Has t) (q : t = ((k : K) + if sine then 1 / 2 else 0) * p) : u ≤ k ∧ k ≤ v := by
  unfold turns at e
  cases d : div o x pi with
  | none => rw [d] at e; cases e
  | some z =>
    rw [d] at e
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at e
    have ⟨r, p0⟩ := div_sound ht hp d
    have main : ∀ z : Box K, z.Has (k : K) → -fl (-z.lo) ≤ k ∧ k ≤ fl z.hi := by
      intro z hz
      simp only [Box.Has] at hz
      have a := floor_ge hf (x := -z.lo) (k := -k) (by rw [Ring.intCast_neg]; grind)
      have b := floor_ge hf (x := z.hi) (k := k) hz.2
      constructor <;> omega
    rw [← e.1, ← e.2]
    cases sine with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at q ⊢
      refine main z ?_
      rwa [q, show ((k : K) + 0) * p / p = k by grind] at r
    | true =>
      simp only [ite_true] at q ⊢
      refine main _ ?_
      have := add_sound (o := o) r (b := -(1 / 2)) (y := ⟨-(1 / 2), -(1 / 2)⟩) (by constructor <;> dsimp only <;> grind)
      rwa [q, show ((k : K) + 1 / 2) * p / p + -(1 / 2) = k by grind] at this

theorem half_pi {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) (t : K) : cs (t - p / 2) = sn t := by
  have d := double h p
  have c := cos_pi h hp
  have s1 := squares h (p / 2)
  have s0 := sin_nonneg h (y := p / 2) (by have := hp.low; grind) (by have := hp.high; grind)
  have e : sn (p / 2) = 1 := by
    have : (sn (p / 2) - 1) * (sn (p / 2) + 1) = 0 := by grind
    grind
  have z : cs (p / 2) = 0 := by
    have : cs (p / 2) * cs (p / 2) = 0 := by rw [e] at s1; grind
    grind
  rw [show t - p / 2 = t + -(p / 2) by grind, h.addC, h.odd, h.even, e, z]; grind

theorem wave_sound {sn cs : K → K} (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) {fl : K → Int} (hf : Floor fl) {sine : Bool} {x pi a b : Box K}
    (hpi : pi.Has p) {u v : Int} (e : turns o fl sine x pi = some (u, v)) (ha : a.Has (if sine then sn x.lo else cs x.lo))
    (hb : b.Has (if sine then sn x.hi else cs x.hi)) {t : K} (ht : x.Has t) : (wave a b u v).Has (if sine then sn t else cs t) := by
  cases sine with
  | false =>
    exact cos_sound h hp hf (fun k l r => turns_sound hf hpi e (t := (k : K) * p) ⟨l, r⟩ (by simp only [Bool.false_eq_true, ite_false]; grind)) ha hb ht
  | true =>
    simp only [ite_true] at *
    have q := cos_sound h hp hf (x := ⟨x.lo - p / 2, x.hi - p / 2⟩) (a := a) (b := b) (from' := u) (to := v)
      (fun k l r => turns_sound hf hpi e (t := (k : K) * p + p / 2) ⟨by dsimp only at l; grind, by dsimp only at r; grind⟩ (by simp only [ite_true]; grind))
      (by rw [half_pi h hp]; exact ha) (by rw [half_pi h hp]; exact hb) (t := t - p / 2) (by simp only [Box.Has] at *; constructor <;> grind)
    rwa [half_pi h hp] at q

/-! ### Formulas -/

/-- The functions, and the constants of them. -/
structure Functions (K : Type) where
  sq : K → K
  e : K → K
  ln : K → K
  sn : K → K
  cs : K → K
  at' : K → K
  pi : K

structure Functions.Right (f : Functions K) : Prop where
  ar : Archimedean K
  root : ∀ x, 0 ≤ x → 0 ≤ f.sq x ∧ f.sq x * f.sq x = x
  exp : IsExp f.e
  log : IsLog f.e f.ln
  trig : IsTrig f.sn f.cs
  arctan : IsArctan f.sn f.cs f.at'
  isPi : IsPi f.sn f.cs f.pi

inductive Fn | sqrt | exp | log | sin | cos | arctan
def Functions.of (f : Functions K) : Fn → K → K
  | .sqrt => f.sq | .exp => f.e | .log => f.ln | .sin => f.sn | .cos => f.cs | .arctan => f.at'
/-- Where a function has a value: the library knows none elsewhere. -/
def Fn.On : Fn → K → Prop
  | .sqrt, x => 0 ≤ x
  | .log, x => 0 < x
  | _, _ => True

/-- i is the number of an argument: F has one for each i in ι. -/
inductive Expr (ι K : Type)
  | arg (i : ι)
  | num (x : K)                       -- a number without the argument
  | neg (a : Expr ι K) | abs (a : Expr ι K)
  | add (a b : Expr ι K) | sub (a b : Expr ι K) | mul (a b : Expr ι K) | div (a b : Expr ι K) | min (a b : Expr ι K) | max (a b : Expr ι K)
  | square (a : Expr ι K)
  | fn (g : Fn) (a : Expr ι K)

variable {ι : Type}

noncomputable def Expr.value (f : Functions K) (x : ι → K) : Expr ι K → K
  | .arg i => x i
  | .num y => y
  | .neg a => -a.value f x
  | .abs a => Box.abs (a.value f x)
  | .add a b => a.value f x + b.value f x
  | .sub a b => a.value f x - b.value f x
  | .mul a b => a.value f x * b.value f x
  | .div a b => a.value f x / b.value f x
  | .min a b => least (a.value f x) (b.value f x)
  | .max a b => greatest (a.value f x) (b.value f x)
  | .square a => a.value f x * a.value f x
  | .fn g a => f.of g (a.value f x)

/-- No divisor is 0, no root of a number below 0, no logarithm of one that is not above 0. -/
def Expr.Defined (f : Functions K) (x : ι → K) : Expr ι K → Prop
  | .arg _ | .num _ => True
  | .neg a | .abs a | .square a => a.Defined f x
  | .add a b | .sub a b | .mul a b | .min a b | .max a b => a.Defined f x ∧ b.Defined f x
  | .div a b => a.Defined f x ∧ b.Defined f x ∧ b.value f x ≠ 0
  | .fn g a => a.Defined f x ∧ g.On (a.value f x)

/-- What the walk uses: the rounding, and the boxes of numbers and of functions at a place. -/
structure Tools (K : Type) [LE K] where
  o : Rounding K
  enc : Fn → K → Box K
  num : K → Box K
  pi : Box K
  fl : K → Int

structure Tools.Right (w : Tools K) (f : Functions K) : Prop where
  enc : ∀ g x, g.On x → (w.enc g x).Has (f.of g x)
  num : ∀ x, (w.num x).Has x
  pi : w.pi.Has f.pi
  fl : Floor w.fl

/-- `function` of box.h. -/
noncomputable def function (w : Tools K) (g : Fn) (x : Box K) : Option (Box K) :=
  match g with
  | .sqrt => if x.hi < 0 then none else some (rising (w.enc .sqrt) ⟨if x.lo < 0 then 0 else x.lo, x.hi⟩)
  | .log => if 0 < x.lo then some (rising (w.enc .log) x) else none
  | .exp | .arctan => some (rising (w.enc g) x)
  | .sin => (turns w.o w.fl true x w.pi).map fun t => wave (w.enc .sin x.lo) (w.enc .sin x.hi) t.1 t.2
  | .cos => (turns w.o w.fl false x w.pi).map fun t => wave (w.enc .cos x.lo) (w.enc .cos x.hi) t.1 t.2

theorem sq_le {f : Functions K} (r : f.Right) {x y : K} (x0 : 0 ≤ x) (h : x ≤ y) : f.sq x ≤ f.sq y := by
  apply Classical.byContradiction
  intro n
  have a := r.root x x0
  have b := r.root y (by grind)
  have := mul_le (show f.sq y ≤ f.sq x by grind) (show f.sq y ≤ f.sq x by grind) a.1 b.1
  have : f.sq x * f.sq x = f.sq y * f.sq y := by grind
  have : (f.sq x - f.sq y) * (f.sq x + f.sq y) = 0 := by grind
  grind

theorem ln_le {f : Functions K} (r : f.Right) {x y : K} (x0 : 0 < x) (h : x ≤ y) : f.ln x ≤ f.ln y := by
  apply Classical.byContradiction
  intro n
  have := exp_grows r.exp r.ar (show f.ln y < f.ln x by grind)
  rw [r.log x x0, r.log y (by grind)] at this
  grind

theorem arctan_le {f : Functions K} (r : f.Right) {x y : K} (h : x ≤ y) : f.at' x ≤ f.at' y := by
  apply Classical.byContradiction
  intro n
  have := arctan_up r.trig r.arctan (x := y) (y := x) (by grind)
  grind

theorem function_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {g : Fn} {x z : Box K} {t : K} (ht : x.Has t) (on : g.On t)
    (h : function w g x = some z) : z.Has (f.of g t) := by
  obtain ⟨t1, t2⟩ := ht
  cases g <;> simp only [function] at h
  case sqrt =>
    split at h <;> cases h
    simp only [Fn.On] at on
    refine rising_sound (x := ⟨if x.lo < 0 then 0 else x.lo, x.hi⟩) (hw.enc .sqrt _ ?_) (hw.enc .sqrt _ ?_) (sq_le r ?_ ?_) (sq_le r on t2)
    · simp only [Fn.On]; split <;> grind
    · simp only [Fn.On]; grind
    · dsimp only; split <;> grind
    · dsimp only; split <;> grind
  case log =>
    split at h <;> cases h
    exact rising_sound (hw.enc .log _ (by assumption)) (hw.enc .log _ (show 0 < x.hi by grind)) (ln_le r (by assumption) t1) (ln_le r on t2)
  case exp => cases h; exact rising_sound (hw.enc .exp _ trivial) (hw.enc .exp _ trivial) (exp_le r.exp r.ar t1) (exp_le r.exp r.ar t2)
  case arctan => cases h; exact rising_sound (hw.enc .arctan _ trivial) (hw.enc .arctan _ trivial) (arctan_le r t1) (arctan_le r t2)
  case sin =>
    cases e : turns w.o w.fl true x w.pi with
    | none => rw [e] at h; cases h
    | some c =>
      rw [e] at h; cases h
      exact wave_sound r.trig r.isPi hw.fl (sine := true) hw.pi e (hw.enc .sin _ trivial) (hw.enc .sin _ trivial) ⟨t1, t2⟩
  case cos =>
    cases e : turns w.o w.fl false x w.pi with
    | none => rw [e] at h; cases h
    | some c =>
      rw [e] at h; cases h
      exact wave_sound r.trig r.isPi hw.fl (sine := false) hw.pi e (hw.enc .cos _ trivial) (hw.enc .cos _ trivial) ⟨t1, t2⟩

/-! ### The walk -/

/-- The sum of the r i * d i. -/
def dot : List ι → (ι → K) → (ι → K) → K
  | [], _, _ => 0
  | i :: I, r, d => r i * d i + dot I r d

/-- I has each argument once. -/
def Whole (I : List ι) : Prop := I.Nodup ∧ ∀ i, i ∈ I

theorem dot_two (I : List ι) (r r' d : ι → K) (a b : K) : dot I (fun i => a * r i + b * r' i) d = a * dot I r d + b * dot I r' d := by
  induction I with
  | nil => simp only [dot]; grind
  | cons i I ih => simp only [dot, ih]; grind

theorem dot_zero (I : List ι) (d : ι → K) : dot I (fun _ => 0) d = 0 := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [dot, ih]; grind

theorem dot_out {I : List ι} {i : ι} (h : i ∉ I) (d : ι → K) : dot I (fun j => if j = i then 1 else 0) d = 0 := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    have h1 : j ≠ i := fun e => h (by rw [e]; exact List.mem_cons_self)
    simp only [dot, ih fun e => h (List.mem_cons_of_mem _ e), ite_eq_right h1]; grind

theorem dot_unit {I : List ι} {i : ι} (n : I.Nodup) (h : i ∈ I) (d : ι → K) : dot I (fun j => if j = i then 1 else 0) d = d i := by
  induction I with
  | nil => cases h
  | cons j I ih =>
    simp only [List.nodup_cons] at n
    simp only [dot]
    by_cases e : j = i
    · subst e; rw [dot_out n.1]; grind
    · rw [ih n.2 (by simp only [List.mem_cons] at h; rcases h with h | h; exact absurd h.symm e; exact h)]; grind

/-- p - q is the sum of the r i * d i, with r i in the box s i. -/
def Steeps (I : List ι) (s : ι → Box K) (p q : K) (d : ι → K) : Prop := ∃ r : ι → K, (∀ i, (s i).Has (r i)) ∧ p - q = dot I r d

/-- All rules for slopes: the difference is the same sum of multiples of those of the operands for all arguments. -/
theorem steeps_two {I : List ι} {s t z : ι → Box K} {p q p' q' u v : K} {d : ι → K} (h : Steeps I s p q d) (k : Steeps I t p' q' d) (a b : K)
    (c : ∀ i r r', (s i).Has r → (t i).Has r' → (z i).Has (a * r + b * r')) (e : u - v = a * (p - q) + b * (p' - q')) : Steeps I z u v d := by
  obtain ⟨r, hr, e1⟩ := h
  obtain ⟨r', hr', e2⟩ := k
  exact ⟨fun i => a * r i + b * r' i, fun i => c i _ _ (hr i) (hr' i), by rw [dot_two, e, e1, e2]⟩
theorem steeps_one {I : List ι} {s z : ι → Box K} {p q u v : K} {d : ι → K} (h : Steeps I s p q d) (a : K)
    (c : ∀ i r, (s i).Has r → (z i).Has (a * r)) (e : u - v = a * (p - q)) : Steeps I z u v d :=
  steeps_two h h a 0 (fun i r _ hr _ => by have := c i r hr; rwa [show a * r + 0 * _ = a * r by grind]) (by grind)

/-- What lies between two numbers is a mean of them, -/
theorem mean {u a b : K} (h : a ≤ u ∧ u ≤ b ∨ b ≤ u ∧ u ≤ a) : ∃ l, (0 ≤ l ∧ l ≤ 1) ∧ u = l * a + (1 - l) * b := by
  by_cases e : a = b
  · exact ⟨0, by constructor <;> grind, by grind⟩
  refine ⟨(u - b) / (a - b), ?_, by grind⟩
  rcases h with h | h
  · rw [show (u - b) / (a - b) = (b - u) / (b - a) by grind]
    exact ⟨div_le_div (by grind) (by grind), div_le' (by grind) (by grind)⟩
  · exact ⟨div_le_div (by grind) (by grind), div_le' (by grind) (by grind)⟩
/-- and a box holds the means of what it holds. -/
theorem has_mean {s : Box K} {a b l : K} (h : 0 ≤ l ∧ l ≤ 1) (ha : s.Has a) (hb : s.Has b) : s.Has (l * a + (1 - l) * b) := by
  simp only [Box.Has] at *
  have := OrderedRing.mul_nonneg h.1 (show 0 ≤ a - s.lo by grind)
  have := OrderedRing.mul_nonneg h.1 (show 0 ≤ s.hi - a by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1 - l by grind) (show 0 ≤ b - s.lo by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1 - l by grind) (show 0 ≤ s.hi - b by grind)
  constructor <;> grind

/-- The value on the piece, the value in the place m, and the slopes, one for each argument, if there are any. -/
structure Slope (ι K : Type) where
  v : Box K
  c : Box K
  s : Option (ι → Box K)

/-- p is the value in the place x, and q that in m. -/
structure Slope.Good (I : List ι) (z : Slope ι K) (p q : K) (d : ι → K) : Prop where
  v : z.v.Has p
  m : z.v.Has q
  c : z.c.Has q
  s : ∀ s, z.s = some s → Steeps I s p q d

noncomputable def one : Box K := ⟨1, 1⟩

/-- `slopeOf` of box.h, for the functions. x is the value of the argument, v and c are those of the result. -/
noncomputable def slopeFn (w : Tools K) (g : Fn) (x : Box K) (s : Box K) (v c : Box K) : Option (Box K) :=
  match g with
  | .sqrt => if x.lo < 0 then none else div w.o s (add w.o v c)
  | .exp => some (mul w.o v s)
  | .log => div w.o s x
  | .sin => (function w .cos x).map fun t => mul w.o t s
  | .cos => (function w .sin x).map fun t => mul w.o (neg t) s
  | .arctan => div w.o s (add w.o one (square w.o x))

/-- min and max: the slope of the one that it is for all x, else one that holds both. -/
noncomputable def slopeMin (x y : Box K) (a b : Box K) : Box K := if x.hi ≤ y.lo then a else if y.hi ≤ x.lo then b else both a b
noncomputable def slopeMax (x y : Box K) (a b : Box K) : Box K := if y.hi ≤ x.lo then a else if x.hi ≤ y.lo then b else both a b

/-- x y is `some` only if both are. -/
def two (x y : Option (ι → Box K)) (f : (ι → Box K) → (ι → Box K) → Option (ι → Box K)) : Option (ι → Box K) := x.bind fun a => y.bind fun b => f a b
/-- Slopes only if there is one for each argument. -/
noncomputable def all (f : ι → Option (Box K)) : Option (ι → Box K) := if ∀ i, ∃ b, f i = some b then some fun i => (f i).getD ⟨0, 0⟩ else none
theorem all_some {f : ι → Option (Box K)} {z : ι → Box K} (h : all f = some z) (i : ι) : f i = some (z i) := by
  unfold all at h
  split at h
  next c => cases h; obtain ⟨b, e⟩ := c i; simp [e]
  · cases h

/-- `BoxWalk::compute`: v by `value` on the piece, c by `value` in m, or v if that says nothing. -/
noncomputable def walk (w : Tools K) (arg : ι → Slope ι K) : Expr ι K → Option (Slope ι K)
  | .arg i => some (arg i)
  | .num y => some ⟨w.num y, w.num y, some fun _ => ⟨0, 0⟩⟩
  | .neg a => (walk w arg a).map fun x => ⟨neg x.v, neg x.c, x.s.map fun s i => neg (s i)⟩
  | .abs a => (walk w arg a).map fun x =>
      ⟨absolute x.v, absolute x.c, x.s.map fun s i => if 0 ≤ x.v.lo then s i else if x.v.hi ≤ 0 then neg (s i) else both (s i) (neg (s i))⟩
  | .add a b => (walk w arg a).bind fun x => (walk w arg b).map fun y =>
      ⟨add w.o x.v y.v, add w.o x.c y.c, two x.s y.s fun s t => some fun i => add w.o (s i) (t i)⟩
  | .sub a b => (walk w arg a).bind fun x => (walk w arg b).map fun y =>
      ⟨add w.o x.v (neg y.v), add w.o x.c (neg y.c), two x.s y.s fun s t => some fun i => add w.o (s i) (neg (t i))⟩
  | .mul a b => (walk w arg a).bind fun x => (walk w arg b).map fun y =>
      ⟨mul w.o x.v y.v, mul w.o x.c y.c, two x.s y.s fun s t => some fun i => add w.o (mul w.o (s i) y.v) (mul w.o x.c (t i))⟩
  | .square a => (walk w arg a).map fun x => ⟨square w.o x.v, square w.o x.c, x.s.map fun s i => mul w.o (s i) (add w.o x.v x.c)⟩
  | .div a b => (walk w arg a).bind fun x => (walk w arg b).bind fun y => (div w.o x.v y.v).map fun v =>
      let c := (div w.o x.c y.c).getD v
      ⟨v, c, two x.s y.s fun s t => all fun i => div w.o (add w.o (s i) (neg (mul w.o c (t i)))) y.v⟩
  | .min a b => (walk w arg a).bind fun x => (walk w arg b).map fun y =>
      ⟨smaller x.v y.v, smaller x.c y.c, two x.s y.s fun s t => some fun i => slopeMin x.v y.v (s i) (t i)⟩
  | .max a b => (walk w arg a).bind fun x => (walk w arg b).map fun y =>
      ⟨larger x.v y.v, larger x.c y.c, two x.s y.s fun s t => some fun i => slopeMax x.v y.v (s i) (t i)⟩
  | .fn g a => (walk w arg a).bind fun x => (function w g x.v).map fun v =>
      let c := (function w g x.c).getD v
      ⟨v, c, x.s.bind fun s => all fun i => slopeFn w g x.v (s i) v c⟩

theorem two_some {x y : Option (ι → Box K)} {f : (ι → Box K) → (ι → Box K) → Option (ι → Box K)} {z : ι → Box K} (h : two x y f = some z) :
    ∃ a b, x = some a ∧ y = some b ∧ f a b = some z := by
  unfold two at h
  cases x <;> cases y <;> simp_all [Option.bind]

variable [Inhabited ι]

/-- The quotient of the differences of a function and of its argument, which does not depend on the slopes of this. -/
theorem slopeFn_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {g : Fn} {x : Box K} {a b : K} (xa : x.Has a) (xb : x.Has b)
    (oa : g.On a) (ob : g.On b) {s v c z : Box K} (va : v.Has (f.of g a)) (vb : v.Has (f.of g b)) (cb : c.Has (f.of g b))
    (h : slopeFn w g x s v c = some z) :
    ∃ t, f.of g a - f.of g b = t * (a - b) ∧ ∀ s z q, slopeFn w g x s v c = some z → s.Has q → z.Has (t * q) := by
  have inside : ∀ t, (a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a) → x.Has t := fun t => has_between xa xb
  cases g <;> simp only [slopeFn] at h
  case sqrt =>
    simp only [Fn.On] at oa ob
    split at h
    · cases h
    next c0 =>
    have n0 : f.of .sqrt a + f.of .sqrt b ≠ 0 := by
      intro n
      have := (add_sound (o := w.o) va cb); rw [n] at this
      unfold div at h
      simp only [Box.Has] at this
      split at h
      · cases h
      next k => exact k this
    refine ⟨1 / (f.of .sqrt a + f.of .sqrt b), ?_, fun s z q h hq => ?_⟩
    · have := sqrt_steep (r.root a oa).2 (r.root b ob).2 (by simpa only [Functions.of] using n0)
      simp only [Functions.of] at *
      rw [this]; grind
    · simp only [slopeFn, ite_eq_right c0] at h
      have := (div_sound hq (add_sound va cb) h).1
      rwa [show 1 / (f.of .sqrt a + f.of .sqrt b) * q = q / (f.of .sqrt a + f.of .sqrt b) by grind]
  case exp =>
    obtain ⟨t, ht, e'⟩ := exp_steep r.exp r.ar va vb
    exact ⟨t, e', fun s z q h hq => by simp only [slopeFn] at h; cases h; exact mul_sound ht hq⟩
  case log =>
    obtain ⟨t, ht, t0, e'⟩ := log_steep r.exp r.ar r.log oa ob xa xb
    refine ⟨1 / t, by simp only [Functions.of]; rw [e']; grind, fun s z q h hq => ?_⟩
    have := (div_sound hq ht h).1
    rwa [show 1 / t * q = q / t by grind]
  case sin =>
    cases k : function w .cos x with
    | none => rw [k] at h; cases h
    | some u =>
      rw [k] at h; cases h
      obtain ⟨t, ht, e'⟩ := sin_steep r.trig r.ar (w := u) (a := a) (b := b) (fun t i => function_sound r hw (inside t i) (show Fn.On .cos t from trivial) k)
      exact ⟨t, e', fun s z q h hq => by simp only [slopeFn, k, Option.map] at h; cases h; exact mul_sound ht hq⟩
  case cos =>
    cases k : function w .sin x with
    | none => rw [k] at h; cases h
    | some u =>
      rw [k] at h; cases h
      obtain ⟨t, ht, e'⟩ := cos_steep r.trig r.ar (w := u) (a := a) (b := b) (fun t i => function_sound r hw (inside t i) (show Fn.On .sin t from trivial) k)
      exact ⟨t, e', fun s z q h hq => by simp only [slopeFn, k, Option.map] at h; cases h; exact mul_sound ht hq⟩
  case arctan =>
    -- the values of t^2 between both places, without the rounding
    have ho : ∀ t, x.Has t → (⟨(absolute x).lo * (absolute x).lo, (absolute x).hi * (absolute x).hi⟩ : Box K).Has (t * t) := by
      intro t ht
      exact square_sound (o := ⟨fun x => x, fun x => x, fun x => by grind, fun x => by grind⟩) ht
    obtain ⟨t, ht, e'⟩ := arctan_steep r.trig r.arctan (a := a) (b := b) (fun t i => ho t (inside t i)) (square_nonneg _)
    have sq : (square w.o x).Has t := by
      have l := w.o.below ((absolute x).lo * (absolute x).lo)
      have u := w.o.above ((absolute x).hi * (absolute x).hi)
      exact ⟨Std.le_trans l ht.1, Std.le_trans ht.2 u⟩
    refine ⟨1 / (1 + t), by simp only [Functions.of]; rw [e']; grind, fun s z q h hq => ?_⟩
    have := (div_sound hq (add_sound (o := w.o) (x := one) (a := 1) (by constructor <;> simp only [one] <;> grind) sq) h).1
    rwa [show 1 / (1 + t) * q = q / (1 + t) by grind]

/-- x and m are places of the piece, and the formula has a value in both. Then v holds both values, c that in m, and the slope the quotient. -/
theorem walk_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} {arg : ι → Slope ι K} {x m d : ι → K} (ha : ∀ i, (arg i).Good I (x i) (m i) d) (t : Expr ι K) :
    ∀ {z : Slope ι K}, t.Defined f x → t.Defined f m → walk w arg t = some z → z.Good I (t.value f x) (t.value f m) d := by
  induction t with
  | arg i => intro z _ _ h; cases h; exact ha i
  | num y =>
    intro z _ _ h; cases h
    exact ⟨hw.num y, hw.num y, hw.num y, fun s e => by cases e; exact ⟨fun _ => 0, fun _ => by constructor <;> dsimp only <;> grind, by rw [dot_zero]; simp only [Expr.value]; grind⟩⟩
  | neg a ih =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    have g := ih d1 d2 h
    refine ⟨neg_sound g.v, neg_sound g.m, neg_sound g.c, fun s e => ?_⟩
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨s', e, rfl⟩ := e
    exact steeps_one (g.s s' e) (-1) (fun i r hr => by rw [show -1 * r = -r by grind]; exact neg_sound hr) (by simp only [Expr.value]; grind)
  | abs a ih =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    have g := ih d1 d2 h
    refine ⟨(absolute_sound g.v).1, (absolute_sound g.m).1, (absolute_sound g.c).1, fun s e => ?_⟩
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨s', e, rfl⟩ := e
    have S := g.s s' e
    have v := g.v
    have c := g.m
    simp only [Box.Has] at v c
    simp only [Expr.value]
    generalize a.value f x = A at *
    generalize a.value f m = B at *
    split
    · rw [show Box.abs A = A by unfold Box.abs; split <;> grind, show Box.abs B = B by unfold Box.abs; split <;> grind]; exact S
    split
    · rw [show Box.abs A = -A by unfold Box.abs; split <;> grind, show Box.abs B = -B by unfold Box.abs; split <;> grind]; exact steeps_one S (-1) (fun i r hr => by rw [show -1 * r = -r by grind]; exact neg_sound hr) (by grind)
    · have b : Box.abs A - Box.abs B = Box.abs A - Box.abs B := rfl
      obtain ⟨l, hl, e⟩ := mean (u := Box.abs A - Box.abs B) (a := A - B) (b := -(A - B)) (by unfold Box.abs; split <;> split <;> grind)
      exact steeps_one S (2 * l - 1) (fun i r hr => by
        rw [show (2 * l - 1) * r = l * r + (1 - l) * -r by grind]; exact has_mean hl (both_left hr) (both_right (neg_sound hr))) (by rw [e]; grind)
  | add a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2 d2.2 h'
    refine ⟨add_sound g.v g'.v, add_sound g.m g'.m, add_sound g.c g'.c, fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    cases e
    exact steeps_two (g.s _ e1) (g'.s _ e2) 1 1 (fun i r r' hr hr' => by rw [show 1 * r + 1 * r' = r + r' by grind]; exact add_sound hr hr') (by simp only [Expr.value]; grind)
  | sub a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2 d2.2 h'
    simp only [Expr.value]
    rw [show a.value f x - b.value f x = a.value f x + -b.value f x by grind, show a.value f m - b.value f m = a.value f m + -b.value f m by grind]
    refine ⟨add_sound g.v (neg_sound g'.v), add_sound g.m (neg_sound g'.m), add_sound g.c (neg_sound g'.c), fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    cases e
    exact steeps_two (g.s _ e1) (g'.s _ e2) 1 (-1) (fun i r r' hr hr' => by rw [show 1 * r + -1 * r' = r + -r' by grind]; exact add_sound hr (neg_sound hr')) (by grind)
  | mul a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2 d2.2 h'
    refine ⟨mul_sound g.v g'.v, mul_sound g.m g'.m, mul_sound g.c g'.c, fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    cases e
    exact steeps_two (g.s _ e1) (g'.s _ e2) (b.value f x) (a.value f m)
      (fun i r r' hr hr' => by rw [show b.value f x * r = r * b.value f x by grind]; exact add_sound (mul_sound hr g'.v) (mul_sound g.c hr')) (by simp only [Expr.value]; grind)
  | square a ih =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    have g := ih d1 d2 h
    refine ⟨square_sound g.v, square_sound g.m, square_sound g.c, fun s e => ?_⟩
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨s', e, rfl⟩ := e
    exact steeps_one (g.s _ e) (a.value f x + a.value f m)
      (fun i r hr => by rw [show (a.value f x + a.value f m) * r = r * (a.value f x + a.value f m) by grind]; exact mul_sound hr (add_sound g.v g.c)) (by simp only [Expr.value]; grind)
  | div a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', v, hv, rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2.1 d2.2.1 h'
    have V := (div_sound g.v g'.v hv).1
    have M := (div_sound g.m g'.m hv).1
    have C : ((div w.o y.c y'.c).getD v).Has (a.value f m / b.value f m) := by
      cases e : div w.o y.c y'.c with
      | none => exact M
      | some c => exact (div_sound g.c g'.c e).1
    refine ⟨V, M, C, fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    have n1 := d1.2.2
    have n2 := d2.2.2
    refine steeps_two (g.s _ e1) (g'.s _ e2) (1 / b.value f x) (-(a.value f m / b.value f m) / b.value f x) (fun i r r' hr hr' => ?_) ?_
    · rw [show 1 / b.value f x * r + -(a.value f m / b.value f m) / b.value f x * r' = (r + -(a.value f m / b.value f m * r')) / b.value f x by grind]
      exact (div_sound (add_sound hr (neg_sound (mul_sound C hr'))) g'.v (all_some e i)).1
    · simp only [Expr.value]
      generalize a.value f x = A at *
      generalize a.value f m = A' at *
      generalize b.value f x = B at *
      generalize b.value f m = B' at *
      grind
  | min a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2 d2.2 h'
    refine ⟨smaller_sound g.v g'.v, smaller_sound g.m g'.m, smaller_sound g.c g'.c, fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    cases e
    have S := g.s _ e1
    have S' := g'.s _ e2
    have v := g.v
    have v' := g'.v
    have c := g.m
    have c' := g'.m
    simp only [Box.Has] at v v' c c'
    simp only [Expr.value]
    unfold slopeMin
    split
    · rw [show least (a.value f x) (b.value f x) = a.value f x by unfold least; split <;> grind,
        show least (a.value f m) (b.value f m) = a.value f m by unfold least; split <;> grind]; exact S
    split
    · rw [show least (a.value f x) (b.value f x) = b.value f x by unfold least; split <;> grind,
        show least (a.value f m) (b.value f m) = b.value f m by unfold least; split <;> grind]; exact S'
    · have i1 := least_le (a.value f x) (b.value f x)
      have i2 := least_le (a.value f m) (b.value f m)
      obtain ⟨l, hl, e⟩ := mean (u := least (a.value f x) (b.value f x) - least (a.value f m) (b.value f m)) (a := a.value f x - a.value f m)
        (b := b.value f x - b.value f m) (by rcases i1.2.2 with j1 | j1 <;> rcases i2.2.2 with j2 | j2 <;> grind)
      exact steeps_two S S' l (1 - l) (fun i r r' hr hr' => has_mean hl (both_left hr) (both_right hr')) e
  | max a b iha ihb =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have g := iha d1.1 d2.1 h
    have g' := ihb d1.2 d2.2 h'
    refine ⟨larger_sound g.v g'.v, larger_sound g.m g'.m, larger_sound g.c g'.c, fun s e => ?_⟩
    obtain ⟨s1, s2, e1, e2, e⟩ := two_some e
    cases e
    have S := g.s _ e1
    have S' := g'.s _ e2
    have v := g.v
    have v' := g'.v
    have c := g.m
    have c' := g'.m
    simp only [Box.Has] at v v' c c'
    simp only [Expr.value]
    unfold slopeMax
    split
    · rw [show greatest (a.value f x) (b.value f x) = a.value f x by unfold greatest; split <;> grind,
        show greatest (a.value f m) (b.value f m) = a.value f m by unfold greatest; split <;> grind]; exact S
    split
    · rw [show greatest (a.value f x) (b.value f x) = b.value f x by unfold greatest; split <;> grind,
        show greatest (a.value f m) (b.value f m) = b.value f m by unfold greatest; split <;> grind]; exact S'
    · have i1 := le_greatest (a.value f x) (b.value f x)
      have i2 := le_greatest (a.value f m) (b.value f m)
      obtain ⟨l, hl, e⟩ := mean (u := greatest (a.value f x) (b.value f x) - greatest (a.value f m) (b.value f m)) (a := a.value f x - a.value f m)
        (b := b.value f x - b.value f m) (by rcases i1.2.2 with j1 | j1 <;> rcases i2.2.2 with j2 | j2 <;> grind)
      exact steeps_two S S' l (1 - l) (fun i r r' hr hr' => has_mean hl (both_left hr) (both_right hr')) e
  | fn g a ih =>
    intro z d1 d2 h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, v, hv, rfl⟩ := h
    have G := ih d1.1 d2.1 h
    have V := function_sound r hw G.v d1.2 hv
    have M := function_sound r hw G.m d2.2 hv
    have C : ((function w g y.c).getD v).Has (f.of g (a.value f m)) := by
      cases e : function w g y.c with
      | none => exact M
      | some c => exact function_sound r hw G.c d2.2 e
    refine ⟨V, M, C, fun s e => ?_⟩
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨s', e1, e⟩ := e
    obtain ⟨t, k, c⟩ := slopeFn_sound r hw G.v G.m d1.2 d2.2 V M C (all_some e default)
    exact steeps_one (G.s _ e1) t (fun i q hq => c _ _ _ (all_some e i) hq) k

/-- `narrow` of box.h, and the same for several arguments in `BoxWalk::run`: the value is in c + the sum of the s (x - m) too. -/
noncomputable def sums (w : Tools K) (arg : ι → Slope ι K) (s : ι → Box K) : List ι → Box K → Box K
  | [], c => c
  | i :: I, c => sums w arg s I (add w.o c (mul w.o (s i) (add w.o (arg i).v (neg (arg i).c))))
noncomputable def narrow (w : Tools K) (I : List ι) (z : Slope ι K) (arg : ι → Slope ι K) : Box K :=
  match z.s with
  | none => z.v
  | some s => common z.v (sums w arg s I z.c)

theorem sums_sound {w : Tools K} {arg : ι → Slope ι K} {s : ι → Box K} {x m r : ι → K} (hr : ∀ i, (s i).Has (r i)) (hx : ∀ i, (arg i).v.Has (x i))
    (hm : ∀ i, (arg i).c.Has (m i)) (I : List ι) : ∀ {c : Box K} {y : K}, c.Has y → (sums w arg s I c).Has (y + dot I r fun i => x i - m i) := by
  induction I with
  | nil => intro c y h; simp only [sums, dot]; rwa [show y + 0 = y by grind]
  | cons i I ih =>
    intro c y h
    simp only [sums, dot]
    rw [show y + (r i * (x i - m i) + dot I r fun i => x i - m i) = y + r i * (x i + -m i) + dot I r fun i => x i - m i by grind]
    exact ih (add_sound h (mul_sound (hr i) (add_sound (hx i) (neg_sound (hm i)))))

theorem narrow_sound {w : Tools K} {I : List ι} {z : Slope ι K} {arg : ι → Slope ι K} {x m : ι → K} {y c : K} (hz : z.Good I y c fun i => x i - m i)
    (hx : ∀ i, (arg i).v.Has (x i)) (hm : ∀ i, (arg i).c.Has (m i)) : (narrow w I z arg).Has y := by
  unfold narrow
  split
  · exact hz.v
  next s e =>
  refine common_sound hz.v ?_
  obtain ⟨r, hr, e⟩ := hz.s s e
  rw [show y = c + dot I r fun i => x i - m i by grind]
  exact sums_sound hr hx hm I hz.c

/-! ### Where there is a value

Of a number below 0 the library takes the root for 0, if it is close to 0. So that F asks for no root of such a number has to be known. All
else follows: where the walk has an answer, no divisor is 0, and no logarithm is asked for a number that has none. -/

/-- No root of a number below 0. -/
def Expr.Roots (f : Functions K) (x : ι → K) : Expr ι K → Prop
  | .arg _ | .num _ => True
  | .neg a | .abs a | .square a => a.Roots f x
  | .add a b | .sub a b | .mul a b | .min a b | .max a b | .div a b => a.Roots f x ∧ b.Roots f x
  | .fn g a => a.Roots f x ∧ (g = .sqrt → 0 ≤ a.value f x)

theorem defined_roots {f : Functions K} {x : ι → K} (t : Expr ι K) : t.Defined f x → t.Roots f x := by
  induction t with
  | arg _ | num _ => exact fun h => h
  | neg a ih | abs a ih | square a ih => exact ih
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | div a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2.1⟩
  | fn g a ih => exact fun h => ⟨ih h.1, fun e => by have := h.2; rw [e] at this; exact this⟩

theorem on_of {w : Tools K} {g : Fn} {x z : Box K} {t : K} (ht : x.Has t) (h : function w g x = some z) (q : g = .sqrt → 0 ≤ t) : g.On t := by
  cases g <;> simp only [Fn.On]
  case sqrt => exact q rfl
  case log =>
    simp only [function] at h
    split at h
    · have := ht.1; grind
    · cases h

/-- The value alone, at any place of the piece. -/
theorem value_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {arg : ι → Slope ι K} {x : ι → K} (ha : ∀ i, (arg i).v.Has (x i)) (t : Expr ι K) :
    ∀ {z : Slope ι K}, t.Roots f x → walk w arg t = some z → t.Defined f x ∧ z.v.Has (t.value f x) := by
  induction t with
  | arg i => intro z _ h; cases h; exact ⟨trivial, ha i⟩
  | num y => intro z _ h; cases h; exact ⟨trivial, hw.num y⟩
  | neg a ih | abs a ih | square a ih =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    have i := ih d h
    first
      | exact ⟨i.1, neg_sound i.2⟩
      | exact ⟨i.1, (absolute_sound i.2).1⟩
      | exact ⟨i.1, square_sound i.2⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have i := iha d.1 h
    have j := ihb d.2 h'
    refine ⟨⟨i.1, j.1⟩, ?_⟩
    first
      | exact add_sound i.2 j.2
      | exact mul_sound i.2 j.2
      | exact smaller_sound i.2 j.2
      | exact larger_sound i.2 j.2
      | (simp only [Expr.value]; rw [show a.value f x - b.value f x = a.value f x + -b.value f x by grind]; exact add_sound i.2 (neg_sound j.2))
  | div a b iha ihb =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', v, hv, rfl⟩ := h
    have i := iha d.1 h
    have j := ihb d.2 h'
    have q := div_sound i.2 j.2 hv
    exact ⟨⟨i.1, j.1, q.2⟩, q.1⟩
  | fn g a ih =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, v, hv, rfl⟩ := h
    have i := ih d.1 h
    have on := on_of i.2 hv d.2
    exact ⟨⟨i.1, on⟩, function_sound r hw i.2 on hv⟩

/-- If there is a slope, then there is a value in m. -/
theorem slope_defined {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {arg : ι → Slope ι K} {m : ι → K} (ha : ∀ i, (arg i).v.Has (m i)) (t : Expr ι K) :
    ∀ {z : Slope ι K} {s : ι → Box K}, walk w arg t = some z → z.s = some s → t.Defined f m := by
  induction t with
  | arg _ | num _ => intros; trivial
  | neg a ih | abs a ih | square a ih =>
    intro z s h e
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨s', e, _⟩ := e
    exact ih h e
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro z s h e
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    obtain ⟨s1, s2, e1, e2, _⟩ := two_some e
    exact ⟨iha h e1, ihb h' e2⟩
  | div a b iha ihb =>
    intro z s h e
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', v, hv, rfl⟩ := h
    obtain ⟨s1, s2, e1, e2, _⟩ := two_some e
    have i := iha h e1
    have j := ihb h' e2
    exact ⟨i, j, (div_sound (value_sound r hw ha a (defined_roots a i) h).2 (value_sound r hw ha b (defined_roots b j) h').2 hv).2⟩
  | fn g a ih =>
    intro z s h e
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, v, hv, rfl⟩ := h
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨s', e1, e⟩ := e
    have i := ih h e1
    have V := (value_sound r hw ha a (defined_roots a i) h).2
    refine ⟨i, on_of V hv fun q => ?_⟩
    have e := all_some e default
    rw [q] at e
    simp only [slopeFn] at e
    split at e
    · cases e
    · have := V.1; grind

/-- x is a place of the piece from A to B. -/
def Within (A B x : ι → K) : Prop := ∀ i, A i ≤ x i ∧ x i ≤ B i

/-- The arguments on the piece from A to B, with the place M. -/
noncomputable def argument (w : Tools K) (A B M : ι → K) (i : ι) : Slope ι K :=
  ⟨⟨(w.num (A i)).lo, (w.num (B i)).hi⟩, w.num (M i), some fun j => if j = i then ⟨1, 1⟩ else ⟨0, 0⟩⟩

theorem argument_has {f : Functions K} {w : Tools K} (hw : w.Right f) {A B M x : ι → K} (hx : Within A B x) (i : ι) : (argument w A B M i).v.Has (x i) :=
  ⟨Std.le_trans (hw.num (A i)).1 (hx i).1, Std.le_trans (hx i).2 (hw.num (B i)).2⟩

theorem argument_good {f : Functions K} {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {A B M x : ι → K} (hx : Within A B x) (hm : Within A B M) (i : ι) :
    (argument w A B M i).Good I (x i) (M i) fun i => x i - M i := by
  refine ⟨argument_has hw hx i, argument_has hw hm i, hw.num (M i), fun s e => ?_⟩
  cases e
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by rw [dot_unit hI.1 (hI.2 i)]⟩
  dsimp only
  split <;> constructor <;> dsimp only <;> grind

/-- The narrower box too, with no condition on m. -/
theorem narrow_right {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {A B M x : ι → K} (hx : Within A B x) (hm : Within A B M) {e : Expr ι K}
    {z : Slope ι K} (h : walk w (argument w A B M) e = some z) (ro : e.Roots f x) : (narrow w I z (argument w A B M)).Has (e.value f x) := by
  have v := value_sound r hw (argument_has hw hx) e ro h
  cases q : z.s with
  | none => unfold narrow; rw [q]; exact v.2
  | some s =>
    exact narrow_sound (walk_sound r hw (argument_good hw hI hx hm) e v.1 (slope_defined r hw (argument_has hw hm) e h q) h) (argument_has hw hx) fun i => hw.num (M i)

/-! ### Functions that test their argument -/

/-- What a run of F may compute: a number, or after rtest L R of a number one of two others. -/
inductive Prog (ι K : Type)
  | ret (e : Expr ι K)
  | test (L R : K) (e : Expr ι K) (left right : Prog ι K)

/-- y is a value of F x: each test may get either answer, if it is right. -/
def Prog.Gives (f : Functions K) (x : ι → K) (y : K) : Prog ι K → Prop
  | .ret e => e.Defined f x ∧ y = e.value f x
  | .test L R e p q => e.Defined f x ∧ (e.value f x < R ∧ p.Gives f x y ∨ L < e.value f x ∧ q.Gives f x y)

def Prog.Roots (f : Functions K) (x : ι → K) : Prog ι K → Prop
  | .ret e => e.Roots f x
  | .test L R e p q => e.Roots f x ∧ (e.value f x < R → p.Roots f x) ∧ (L < e.value f x → q.Roots f x)

/-- What the boxes say of rtest L R for the whole piece: is left right for all numbers, is right; may left be right for some, may right. -/
structure Say where
  left : Bool
  right : Bool
  someLeft : Bool
  someRight : Bool

noncomputable def say (w : Tools K) (L R : K) (v : Box K) : Say :=
  ⟨decide (v.hi < (w.num R).lo), decide ((w.num L).hi < v.lo), !decide ((w.num R).hi ≤ v.lo), !decide (v.hi ≤ (w.num L).lo)⟩

/-- `answers_between`: the argument itself is tested, and nothing is rounded. -/
noncomputable def sayArg (A B L R : K) : Say := ⟨decide (B < R), decide (L < A), decide (A < R), decide (L < B)⟩

/-- `box_tells` and `box_answers`: first by the values alone; with the slopes if that is not enough. -/
noncomputable def says (w : Tools K) (I : List ι) (A B M : ι → K) (L R : K) (e : Expr ι K) (enough : Say → Bool) : Option Say :=
  (walk w (argument w A B M) e).map fun z =>
    if enough (say w L R z.v) then say w L R z.v else say w L R (narrow w I z (argument w A B M))

structure Say.Right (s : Say) (L R v : K) : Prop where
  left : s.left = true → v < R
  right : s.right = true → L < v
  noLeft : s.someLeft = false → ¬ v < R
  noRight : s.someRight = false → ¬ L < v

theorem say_right {f : Functions K} {w : Tools K} (hw : w.Right f) {L R v : K} {b : Box K} (h : b.Has v) : (say w L R b).Right L R v := by
  have l := hw.num L
  have u := hw.num R
  simp only [Box.Has] at h l u
  constructor <;> simp only [say, decide_eq_true_eq, Bool.not_eq_false', decide_eq_true_eq] <;> intro q <;> grind

def told (s : Say) : Bool := s.left || s.right
def plain (s : Say) : Bool := s.left && !s.someRight || s.right && !s.someLeft || s.left && s.right

/-- `answers_on`: what is known of a test in F. -/
noncomputable def answers (w : Tools K) (I : List ι) (A B M : ι → K) (L R : K) : Expr ι K → Option Say
  | .arg i => some (sayArg (A i) (B i) L R)
  | e => says w I A B M L R e plain

theorem says_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {A B M : ι → K} {L R : K} {e : Expr ι K} {n : Say → Bool} (hm : Within A B M) {s : Say}
    (h : says w I A B M L R e n = some s) {x : ι → K} (hx : Within A B x) (ro : e.Roots f x) : e.Defined f x ∧ s.Right L R (e.value f x) := by
  simp only [says, Option.map_eq_some_iff] at h
  obtain ⟨z, h, t⟩ := h
  have v := value_sound r hw (argument_has hw hx) e ro h
  refine ⟨v.1, ?_⟩
  split at t <;> cases t
  · exact say_right hw v.2
  · exact say_right hw (narrow_right r hw hI hx hm h ro)

theorem answers_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {A B M : ι → K} {L R : K} {e : Expr ι K} (hm : Within A B M) {s : Say}
    (h : answers w I A B M L R e = some s) {x : ι → K} (hx : Within A B x) (ro : e.Roots f x) : e.Defined f x ∧ s.Right L R (e.value f x) := by
  unfold answers at h
  split at h
  next i =>
    cases h
    have := hx i
    refine ⟨trivial, ?_⟩
    constructor <;> simp only [sayArg, Expr.value, decide_eq_true_eq, decide_eq_false_iff_not] <;> intro q <;> grind
  · exact says_sound r hw hI hm h hx ro

/-- `code_of_all`: 1 F x < R for all x, 2 F x > L for all x, 3 both, 0 neither, 4 nothing known. An answer of a test that may be right for some x
is tried. 1 if one that is right for all x says 1, 6 if only another one does; 2 if all that are tried do. -/
noncomputable def code (w : Tools K) (I : List ι) (A B M : ι → K) (L R : K) : Prog ι K → Nat
  | .ret e => match says w I A B M L R e told with
    | some s => s.left.toNat + 2 * s.right.toNat
    | none => 4
  | .test l r e p q => match answers w I A B M l r e with
    | none => 4
    | some s =>
      if s.left = true ∧ s.someRight = false then code w I A B M L R p
      else if s.right = true ∧ s.someLeft = false then code w I A B M L R q
      else if s.left = true ∨ s.right = true then
        let i := code w I A B M L R p
        let j := code w I A B M L R q
        if i = 1 ∧ s.left = true then 1 else if j = 1 ∧ s.right = true then 1
        else if i = 1 ∨ i = 6 ∨ j = 1 ∨ j = 6 then 6
        else if (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3) then 2 else 0
      else 4

/-- F has a value for x, and all are above L. -/
def Above (f : Functions K) (F : Prog ι K) (L : K) (x : ι → K) : Prop := (∃ y, F.Gives f x y) ∧ ∀ y, F.Gives f x y → L < y

theorem code_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {A B M : ι → K} {L R : K} (hm : Within A B M) {x : ι → K} (hx : Within A B x) (F : Prog ι K) :
    F.Roots f x → ((code w I A B M L R F = 2 ∨ code w I A B M L R F = 3) → Above f F L x) ∧
      ((code w I A B M L R F = 1 ∨ code w I A B M L R F = 3) → ∃ y, F.Gives f x y ∧ y < R) := by
  induction F with
  | ret e =>
    intro ro
    simp only [code]
    cases t : says w I A B M L R e told with
    | none => simp
    | some s =>
      have ⟨d, q⟩ := says_sound r hw hI hm t hx ro
      obtain ⟨a, b, c, c'⟩ := s
      constructor
      · intro c
        have hb : b = true := by cases a <;> cases b <;> simp at c ⊢
        exact ⟨⟨_, d, rfl⟩, fun y hy => by rw [hy.2]; exact q.right hb⟩
      · intro c
        have ha : a = true := by cases a <;> cases b <;> simp at c ⊢
        exact ⟨_, ⟨d, rfl⟩, q.left ha⟩
  | test l u e p q ihp ihq =>
    intro ro
    simp only [code]
    cases t : answers w I A B M l u e with
    | none => simp
    | some s =>
      have ⟨d, g⟩ := answers_sound r hw hI hm t hx ro.1
      dsimp only
      split
      next c =>
        have v := g.left c.1
        have n := g.noRight c.2
        have i := ihp (ro.2.1 v)
        refine ⟨fun c => ?_, fun c => ?_⟩
        · obtain ⟨⟨y, hy⟩, a⟩ := i.1 c
          exact ⟨⟨y, d, .inl ⟨v, hy⟩⟩, fun y hy => by rcases hy.2 with h | h; exact a y h.2; exact absurd h.1 n⟩
        · obtain ⟨y, hy, b⟩ := i.2 c
          exact ⟨y, ⟨d, .inl ⟨v, hy⟩⟩, b⟩
      split
      next c =>
        have v := g.right c.1
        have n := g.noLeft c.2
        have i := ihq (ro.2.2 v)
        refine ⟨fun c => ?_, fun c => ?_⟩
        · obtain ⟨⟨y, hy⟩, a⟩ := i.1 c
          exact ⟨⟨y, d, .inr ⟨v, hy⟩⟩, fun y hy => by rcases hy.2 with h | h; exact absurd h.1 n; exact a y h.2⟩
        · obtain ⟨y, hy, b⟩ := i.2 c
          exact ⟨y, ⟨d, .inr ⟨v, hy⟩⟩, b⟩
      split
      next c =>
        split
        next one => 
          refine ⟨by simp, fun _ => ?_⟩
          have v := g.left one.2
          obtain ⟨y, hy, b⟩ := (ihp (ro.2.1 v)).2 (.inl one.1)
          exact ⟨y, ⟨d, .inl ⟨v, hy⟩⟩, b⟩
        split
        next one =>
          refine ⟨by simp, fun _ => ?_⟩
          have v := g.right one.2
          obtain ⟨y, hy, b⟩ := (ihq (ro.2.2 v)).2 (.inl one.1)
          exact ⟨y, ⟨d, .inr ⟨v, hy⟩⟩, b⟩
        split
        · simp
        split
        next two =>
          refine ⟨fun _ => ⟨?_, ?_⟩, by simp⟩
          · rcases c with c | c
            · have v := g.left c
              obtain ⟨y, hy⟩ := ((ihp (ro.2.1 v)).1 two.1).1
              exact ⟨y, d, .inl ⟨v, hy⟩⟩
            · have v := g.right c
              obtain ⟨y, hy⟩ := ((ihq (ro.2.2 v)).1 two.2).1
              exact ⟨y, d, .inr ⟨v, hy⟩⟩
          · intro y hy
            rcases hy.2 with h | h
            · exact ((ihp (ro.2.1 h.1)).1 two.1).2 y h.2
            · exact ((ihq (ro.2.2 h.1)).1 two.2).2 y h.2
        · simp
      · simp

/-! ### `pieces`: everywhere, or except_at T -/

/-- x with y in place of the argument i. -/
noncomputable def set (x : ι → K) (i : ι) (y : K) : ι → K := fun j => if j = i then y else x j
/-- The corners of a piece. -/
noncomputable def corners (A B : ι → K) : List ι → List (ι → K)
  | [] => [A]
  | i :: I => corners A B I ++ (corners A B I).map fun x => set x i (B i)
noncomputable def middle (A B : ι → K) : ι → K := fun i => (A i + B i) / 2

theorem corners_within {A B : ι → K} (o : ∀ i, A i ≤ B i) (I : List ι) : ∀ T ∈ corners A B I, Within A B T := by
  induction I with
  | nil => intro T h i; simp only [corners, List.mem_singleton] at h; subst h; have := o i; constructor <;> grind
  | cons i I ih =>
    intro T h
    simp only [corners, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨x, h, rfl⟩
    · exact ih T h
    · intro j
      have := ih x h j
      have := o j
      unfold set; split
      next e => subst e; constructor <;> grind
      · assumption

/-- The tools may be others on each piece, as the library takes more bits for short ones; and `which` may choose the argument whose interval is cut
as it likes. `none` is the error that nothing is decided. -/
noncomputable def pieces (w : (ι → K) → (ι → K) → Nat → Tools K) (which : (ι → K) → (ι → K) → Nat → ι) (I : List ι) (L R : K) (F : Prog ι K) :
    Nat → Nat → (ι → K) → (ι → K) → Option (Option (ι → K))
  | n, d, A, B =>
    let c := code (w A B d) I A B (middle A B) L R F
    if c = 2 ∨ c = 3 then some none
    else if c = 1 then some (some A)
    else match (if c = 6 then (corners A B I).find? fun T => code (w A B d) I T T (middle T T) L R F = 1 else none) with
      | some T => some (some T)
      | none => match n with
        | 0 => none
        | n + 1 =>
          let i := which A B d
          match pieces w which I L R F n (d + 1) A (set B i ((A i + B i) / 2)) with
          | some none => pieces w which I L R F n (d + 1) (set A i ((A i + B i) / 2)) B
          | e => e

/-- above_in with R = L + Tol: `everywhere` is right for every x, and in T there is a value below R. above_on is the case of one argument. -/
theorem pieces_sound {f : Functions K} (r : f.Right) {w : (ι → K) → (ι → K) → Nat → Tools K} (hw : ∀ A B n, (w A B n).Right f) {which : (ι → K) → (ι → K) → Nat → ι}
    {I : List ι} (hI : Whole I) {L R : K} {F : Prog ι K} (n : Nat) :
    ∀ {d : Nat} {A B : ι → K}, (∀ i, A i ≤ B i) → (∀ x, Within A B x → F.Roots f x) → ∀ {e : Option (ι → K)}, pieces w which I L R F n d A B = some e →
      match e with
      | none => ∀ x, Within A B x → Above f F L x
      | some T => Within A B T ∧ ∃ y, F.Gives f T y ∧ y < R := by
  have mid : ∀ {A B : ι → K}, (∀ i, A i ≤ B i) → Within A B (middle A B) := by
    intro A B o i; have := o i; unfold middle; constructor <;> grind
  have start : ∀ (d : Nat) {A B : ι → K}, (∀ i, A i ≤ B i) → (∀ x, Within A B x → F.Roots f x) → ∀ {e : Option (ι → K)} {rest : Option (Option (ι → K))},
      (if code (w A B d) I A B (middle A B) L R F = 2 ∨ code (w A B d) I A B (middle A B) L R F = 3 then some none
        else if code (w A B d) I A B (middle A B) L R F = 1 then some (some A)
        else match (if code (w A B d) I A B (middle A B) L R F = 6 then (corners A B I).find? fun T => code (w A B d) I T T (middle T T) L R F = 1 else none) with
          | some T => some (some T)
          | none => rest) = some e →
      (match e with
        | none => ∀ x, Within A B x → Above f F L x
        | some T => Within A B T ∧ ∃ y, F.Gives f T y ∧ y < R) ∨ rest = some e := by
    intro d A B o ro e rest h
    have s := fun {x} (hx : Within A B x) => code_sound r (hw A B d) hI (A := A) (B := B) (M := middle A B) (L := L) (R := R) (mid o) hx F (ro x hx)
    have hA : Within A B A := fun i => by have := o i; constructor <;> grind
    split at h
    next c => cases h; exact .inl fun x hx => (s hx).1 c
    split at h
    next c => cases h; exact .inl ⟨hA, (s hA).2 (.inl c)⟩
    split at h
    next T q =>
      cases h
      split at q
      · have hT := corners_within o I T (List.mem_of_find?_eq_some q)
        have c := List.find?_some q
        simp only [decide_eq_true_eq] at c
        exact .inl ⟨hT, (code_sound r (hw A B d) hI (A := T) (B := T) (M := middle T T) (L := L) (R := R) (mid fun i => by grind) (x := T)
          (fun i => by constructor <;> grind) F (ro T hT)).2 (.inl c)⟩
      · cases q
    · exact .inr h
  induction n with
  | zero =>
    intro d A B o ro e h
    unfold pieces at h
    rcases start d o ro h with g | g
    · exact g
    · cases g
  | succ n ih =>
    intro d A B o ro e h
    unfold pieces at h
    rcases start d o ro h with g | h
    · exact g
    dsimp only at h
    generalize which A B d = i at h
    have oi := o i
    have inl : ∀ {x}, Within A (set B i ((A i + B i) / 2)) x → Within A B x := by
      intro x hx j; have := hx j; have := o j; unfold set at *; split at * <;> constructor <;> grind
    have inr : ∀ {x}, Within (set A i ((A i + B i) / 2)) B x → Within A B x := by
      intro x hx j; have := hx j; have := o j; unfold set at *; split at * <;> constructor <;> grind
    have left := fun {e} => ih (d := d + 1) (A := A) (B := set B i ((A i + B i) / 2)) (fun j => by have := o j; unfold set; split <;> grind) (fun x hx => ro x (inl hx)) (e := e)
    have right := fun {e} => ih (d := d + 1) (A := set A i ((A i + B i) / 2)) (B := B) (fun j => by have := o j; unfold set; split <;> grind) (fun x hx => ro x (inr hx)) (e := e)
    split at h
    next q =>
      have l := left q
      have u := right h
      cases e with
      | none =>
        intro x hx
        rcases Std.le_total (a := x i) (b := (A i + B i) / 2) with c | c
        · exact l x fun j => by have := hx j; unfold set; split <;> constructor <;> grind
        · exact u x fun j => by have := hx j; unfold set; split <;> constructor <;> grind
      | some T => exact ⟨inr u.1, u.2⟩
    next q =>
      have l := left h
      cases e with
      | none => exact absurd h q
      | some T => exact ⟨inl l.1, l.2⟩

/-! ### The least value -/

/-- The arguments as in `argument`, but m is any place of the piece too. So the slopes hold for each two places. -/
noncomputable def anyPlace (w : Tools K) (A B : ι → K) (i : ι) : Slope ι K :=
  ⟨⟨(w.num (A i)).lo, (w.num (B i)).hi⟩, ⟨(w.num (A i)).lo, (w.num (B i)).hi⟩, some fun j => if j = i then ⟨1, 1⟩ else ⟨0, 0⟩⟩

/-- What is known of a part: F x >= lo on all of it; in its middle F is at most hi; side i is 1: F nowhere falls when the argument i alone grows, -1: it
nowhere rises. -/
structure Ends (ι K : Type) where
  lo : K
  hi : K
  side : ι → Int

structure Part (ι K : Type) where
  A : ι → K
  B : ι → K

noncomputable def Part.mid (P : Part ι K) : ι → K := middle P.A P.B

noncomputable def sidesOf : Option (ι → Box K) → ι → Int
  | none, _ => 0
  | some s, i => if 0 ≤ (s i).lo then 1 else if (s i).hi ≤ 0 then -1 else 0

/-- `box_least` and `ends_of_all`. The slopes for each two places are wider, so they are asked for only where those from the middle have a side. -/
noncomputable def ends (w : Tools K) (I : List ι) (P : Part ι K) : Prog ι K → Option (Ends ι K)
  | .ret e => (walk w (argument w P.A P.B P.mid) e).map fun z =>
      ⟨(narrow w I z (argument w P.A P.B P.mid)).lo, z.c.hi,
        if ∃ i, sidesOf z.s i ≠ 0 then sidesOf ((walk w (anyPlace w P.A P.B) e).bind fun z => z.s) else fun _ => 0⟩
  | .test l r e p q => match answers w I P.A P.B P.mid l r e with
    | none => none
    | some s =>
      if s.left = true ∧ s.someRight = false then ends w I P p
      else if s.right = true ∧ s.someLeft = false then ends w I P q
      else if s.left = true ∨ s.right = true then
        match ends w I P p, ends w I P q with
        | some a, some b => some ⟨least a.lo b.lo, greatest a.hi b.hi, fun _ => 0⟩
        | _, _ => none
      else none

/-- The value of c in the place m, whether there is a slope or not. -/
theorem place_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {arg : ι → Slope ι K} {m : ι → K} (hv : ∀ i, (arg i).v.Has (m i)) (hc : ∀ i, (arg i).c.Has (m i)) (t : Expr ι K) :
    ∀ {z : Slope ι K}, t.Defined f m → walk w arg t = some z → z.c.Has (t.value f m) := by
  have V := fun (t : Expr ι K) {z : Slope ι K} (d : t.Defined f m) (h : walk w arg t = some z) => (value_sound r hw hv t (defined_roots t d) h).2
  induction t with
  | arg i => intro z _ h; cases h; exact hc i
  | num y => intro z _ h; cases h; exact hw.num y
  | neg a ih | abs a ih | square a ih =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff] at h
    obtain ⟨y, h, rfl⟩ := h
    have i := ih d h
    first
      | exact neg_sound i
      | exact (absolute_sound i).1
      | exact square_sound i
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', rfl⟩ := h
    have i := iha d.1 h
    have j := ihb d.2 h'
    first
      | exact add_sound i j
      | exact mul_sound i j
      | exact smaller_sound i j
      | exact larger_sound i j
      | (simp only [Expr.value]; rw [show a.value f m - b.value f m = a.value f m + -b.value f m by grind]; exact add_sound i (neg_sound j))
  | div a b iha ihb =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, y', h', v, hv, rfl⟩ := h
    dsimp only
    cases e : div w.o y.c y'.c with
    | none => exact (div_sound (V a d.1 h) (V b d.2.1 h') hv).1
    | some c => exact (div_sound (iha d.1 h) (ihb d.2.1 h') e).1
  | fn g a ih =>
    intro z d h
    simp only [walk, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨y, h, v, hv, rfl⟩ := h
    dsimp only
    cases e : function w g y.c with
    | none => exact function_sound r hw (V a d.1 h) d.2 hv
    | some c => exact function_sound r hw (ih d.1 h) d.2 e

/-- `zeros` is for functions of one number. -/
abbrev at1 (x : K) : Unit → K := fun _ => x
theorem whole1 : Whole [()] := ⟨by simp, by simp⟩
theorem within1 {A B x : K} (h : A ≤ x ∧ x ≤ B) : Within (at1 A) (at1 B) (at1 x) := fun _ => h

theorem dot_one {I : List ι} {i : ι} (n : I.Nodup) (h : i ∈ I) (r : ι → K) (c : K) : dot I r (fun j => if j = i then c else 0) = r i * c := by
  have out : ∀ (I : List ι), i ∉ I → dot I r (fun j => if j = i then c else 0) = 0 := by
    intro I
    induction I with
    | nil => intro _; rfl
    | cons j I ih =>
      intro h
      have h1 : j ≠ i := fun e => h (by rw [e]; exact List.mem_cons_self)
      simp only [dot, ih fun q => h (List.mem_cons_of_mem _ q), ite_eq_right h1]; grind
  induction I with
  | nil => cases h
  | cons j I ih =>
    simp only [List.nodup_cons] at n
    simp only [dot]
    rcases List.mem_cons.1 h with e | e
    · subst e; rw [out I n.1, ite_eq_left rfl]; grind
    · have h1 : j ≠ i := fun q => n.1 (by rw [q]; exact e)
      rw [ih n.2 e, ite_eq_right h1]; grind

/-- What `ends` says of the part is right. -/
structure Ends.Right (E : Ends ι K) (f : Functions K) (F : Prog ι K) (P : Part ι K) : Prop where
  lo : ∀ x, Within P.A P.B x → ∀ y, F.Gives f x y → E.lo ≤ y
  hi : ∀ y, F.Gives f P.mid y → y ≤ E.hi
  value : F.Roots f P.mid → ∃ y, F.Gives f P.mid y
  side : (∀ x, Within P.A P.B x → F.Roots f x) → ∀ i c, 0 < E.side i ∧ c = P.A i ∨ E.side i < 0 ∧ c = P.B i → ∀ x, Within P.A P.B x → ∀ y, F.Gives f x y →
    ∃ y', F.Gives f (set x i c) y' ∧ y' ≤ y

theorem set_within {A B x : ι → K} {i : ι} {c : K} (h : Within A B x) (hc : A i ≤ c ∧ c ≤ B i) : Within A B (set x i c) := by
  intro j; unfold set; split
  next e => rw [e]; exact hc
  · exact h j

theorem mid_within {P : Part ι K} (o : ∀ i, P.A i ≤ P.B i) : Within P.A P.B P.mid := by
  intro i; have := o i; unfold Part.mid middle; constructor <;> grind

theorem ends_sound {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f) {I : List ι} (hI : Whole I) {P : Part ι K} (o : ∀ i, P.A i ≤ P.B i) (F : Prog ι K) :
    ∀ {E : Ends ι K}, ends w I P F = some E → E.Right f F P := by
  have hm := mid_within o
  have end_in : ∀ {n : Int} {i : ι} {c : K}, 0 < n ∧ c = P.A i ∨ n < 0 ∧ c = P.B i → P.A i ≤ c ∧ c ≤ P.B i := by
    intro n i c h
    have := o i
    rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> constructor <;> grind
  induction F with
  | ret e =>
    intro E h
    simp only [ends, Option.map_eq_some_iff] at h
    obtain ⟨z, h, rfl⟩ := h
    have hM := argument_has hw (M := P.mid) hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [hy.2]
      exact (narrow_right r hw hI hx hm h (defined_roots e hy.1)).1
    · intro y hy
      rw [hy.2]
      exact (place_sound r hw hM (fun i => hw.num (P.mid i)) e hy.1 h).2
    · intro ro
      exact ⟨_, (value_sound r hw hM e ro h).1, rfl⟩
    · intro ro i c hc x hx y hy
      dsimp only at hc
      have hx' := set_within hx (end_in hc)
      split at hc
      · cases q : (walk w (anyPlace w P.A P.B) e).bind fun z => z.s with
        | none => rw [q] at hc; simp only [sidesOf] at hc; omega
        | some s =>
          rw [q] at hc
          obtain ⟨z', h', hs⟩ := Option.bind_eq_some_iff.1 q
          have has : ∀ x, Within P.A P.B x → ∀ i, (anyPlace w P.A P.B i).v.Has (x i) := fun x hx i =>
            ⟨Std.le_trans (hw.num (P.A i)).1 (hx i).1, Std.le_trans (hx i).2 (hw.num (P.B i)).2⟩
          have d' := (value_sound r hw (has _ hx') e (ro _ hx') h').1
          have good : ∀ j, (anyPlace w P.A P.B j).Good I (x j) (set x i c j) fun j => x j - set x i c j := fun j =>
            ⟨has x hx j, has _ hx' j, has _ hx' j, fun s e => by
              cases e
              refine ⟨fun k => if k = j then 1 else 0, fun k => ?_, by rw [dot_unit hI.1 (hI.2 j)]⟩
              dsimp only
              split <;> constructor <;> dsimp only <;> grind⟩
          obtain ⟨t, ht, e1⟩ := (walk_sound r hw good e hy.1 d' h').s s hs
          rw [show (fun j => x j - set x i c j) = fun j => if j = i then x i - c else 0 by
            funext j; unfold set; split
            next e => rw [e]
            · grind, dot_one hI.1 (hI.2 i)] at e1
          refine ⟨_, ⟨d', rfl⟩, ?_⟩
          rw [hy.2]
          have ti := ht i
          have xi := hx i
          simp only [sidesOf] at hc
          rcases hc with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · split at n
            · have := OrderedRing.mul_nonneg (show 0 ≤ t i by have := ti.1; grind) (show 0 ≤ x i - P.A i by grind)
              grind
            · split at n <;> omega
          · split at n
            · omega
            split at n
            · have := OrderedRing.mul_nonneg (show 0 ≤ -t i by have := ti.2; grind) (show 0 ≤ P.B i - x i by grind)
              grind
            · omega
      · dsimp only at hc; omega
  | test l u e p q ihp ihq =>
    intro E h
    simp only [ends] at h
    cases t : answers w I P.A P.B P.mid l u e with
    | none => rw [t] at h; cases h
    | some s =>
      rw [t] at h
      dsimp only at h
      have g := fun {x} (hx : Within P.A P.B x) (ro : e.Roots f x) => answers_sound r hw hI hm t hx ro
      split at h
      next c =>
        have i := ihp h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx y hy
          rcases hy.2 with k | k
          · exact i.lo x hx y k.2
          · exact absurd k.1 ((g hx (defined_roots e hy.1)).2.noRight c.2)
        · intro y hy
          rcases hy.2 with k | k
          · exact i.hi y k.2
          · exact absurd k.1 ((g hm (defined_roots e hy.1)).2.noRight c.2)
        · intro ro
          have ⟨d, k⟩ := g hm ro.1
          have v := k.left c.1
          exact (i.value (ro.2.1 v)).imp fun y hy => ⟨d, .inl ⟨v, hy⟩⟩
        · intro ro j b hb x hx y hy
          have hx' := set_within hx (end_in hb)
          have ⟨d, k⟩ := g hx' (ro _ hx').1
          have v := k.left c.1
          rcases hy.2 with k | k
          · obtain ⟨y', h1, h2⟩ := i.side (fun x hx => (ro x hx).2.1 ((g hx (ro x hx).1).2.left c.1)) j b hb x hx y k.2
            exact ⟨y', ⟨d, .inl ⟨v, h1⟩⟩, h2⟩
          · exact absurd k.1 ((g hx (defined_roots e hy.1)).2.noRight c.2)
      split at h
      next c =>
        have i := ihq h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx y hy
          rcases hy.2 with k | k
          · exact absurd k.1 ((g hx (defined_roots e hy.1)).2.noLeft c.2)
          · exact i.lo x hx y k.2
        · intro y hy
          rcases hy.2 with k | k
          · exact absurd k.1 ((g hm (defined_roots e hy.1)).2.noLeft c.2)
          · exact i.hi y k.2
        · intro ro
          have ⟨d, k⟩ := g hm ro.1
          have v := k.right c.1
          exact (i.value (ro.2.2 v)).imp fun y hy => ⟨d, .inr ⟨v, hy⟩⟩
        · intro ro j b hb x hx y hy
          have hx' := set_within hx (end_in hb)
          have ⟨d, k⟩ := g hx' (ro _ hx').1
          have v := k.right c.1
          rcases hy.2 with k | k
          · exact absurd k.1 ((g hx (defined_roots e hy.1)).2.noLeft c.2)
          · obtain ⟨y', h1, h2⟩ := i.side (fun x hx => (ro x hx).2.2 ((g hx (ro x hx).1).2.right c.1)) j b hb x hx y k.2
            exact ⟨y', ⟨d, .inr ⟨v, h1⟩⟩, h2⟩
      split at h
      next c =>
        split at h
        next a b ha hb =>
          cases h
          have i := ihp ha
          have j := ihq hb
          have l := least_le a.lo b.lo
          have u := le_greatest a.hi b.hi
          refine ⟨?_, ?_, ?_, fun _ _ _ s => by dsimp only at s; omega⟩
          · intro x hx y hy
            dsimp only
            rcases hy.2 with k | k
            · have := i.lo x hx y k.2; grind
            · have := j.lo x hx y k.2; grind
          · intro y hy
            dsimp only
            rcases hy.2 with k | k
            · have := i.hi y k.2; grind
            · have := j.hi y k.2; grind
          · intro ro
            have ⟨d, k⟩ := g hm ro.1
            rcases c with c | c
            · have v := k.left c
              exact (i.value (ro.2.1 v)).imp fun y hy => ⟨d, .inl ⟨v, hy⟩⟩
            · have v := k.right c
              exact (j.value (ro.2.2 v)).imp fun y hy => ⟨d, .inr ⟨v, hy⟩⟩
        · cases h
      · cases h

/-- The best value found, and its place. -/
abbrev Best (ι K : Type) := Option (K × (ι → K))

/-- The part cannot hold a value below H - Eps. -/
def Past (Eps : K) (U : Best ι K) (E : Option (Ends ι K)) : Prop := ∃ H T e, U = some (H, T) ∧ E = some e ∧ H - Eps ≤ e.lo

/-- `at_sides`: of the argument i only one end is left if F has the side i. -/
noncomputable def atSides (P : Part ι K) (side : ι → Int) : Part ι K :=
  ⟨fun i => if side i < 0 then P.B i else P.A i, fun i => if 0 < side i then P.A i else P.B i⟩

/-- `halved`: nothing, if the part cannot hold a value below Hi - Eps; else the sides where the least value is taken, or both halves of the argument that `which` names. -/
noncomputable def halve (which : Part ι K → Option (Ends ι K) → ι) (Eps : K) (U : Best ι K) (P : Part ι K) (E : Option (Ends ι K)) : List (Part ι K) :=
  let side := (E.map Ends.side).getD fun _ => 0
  if Past Eps U E then []
  else if ∃ i, side i ≠ 0 ∧ P.A i < P.B i then [atSides P side]
  else if ∀ i, P.A i = P.B i then [P]
  else
    let i := which P E
    [⟨P.A, set P.B i (P.mid i)⟩, ⟨set P.A i (P.mid i), P.B⟩]

/-- The better of the best value so far and the one in the middle M. -/
noncomputable def pick (M : ι → K) : Option (Ends ι K) → Best ι K → Best ι K
  | none, U => U
  | some e, none => some (e.hi, M)
  | some e, some (H, T) => if e.hi < H then some (e.hi, M) else some (H, T)

/-- `tried`: all parts, and the best value found, which is F T =< H. ask may take as many bits as it likes, and may look at U. -/
noncomputable def tried (ask : Part ι K → Best ι K → Option (Ends ι K)) : List (Part ι K) → Best ι K → Best ι K × List (Part ι K × Option (Ends ι K))
  | [], U => (U, [])
  | P :: Ps, U =>
    let E := ask P U
    let U' := pick P.mid E U
    ((tried ask Ps U').1, (P, E) :: (tried ask Ps U').2)

/-- All parts are on the level d, and n more are allowed. ask and which may depend on the level. -/
noncomputable def level (ask : Nat → Part ι K → Best ι K → Option (Ends ι K)) (which : Nat → Part ι K → Option (Ends ι K) → ι) (Eps : K) : Nat → Nat → List (Part ι K) → Best ι K → Option (Best ι K)
  | _, _, [], U => some U
  | 0, _, _ :: _, _ => none
  | n + 1, d, P :: Ps, U =>
    let t := tried (ask d) (P :: Ps) U
    level ask which Eps n (d + 1) (t.2.flatMap fun (P, E) => halve (which d) Eps t.1 P E) t.1

section search
variable (f : Functions K) (F : Prog ι K) (A B : ι → K) (Eps : K)

/-- A part of the box from A to B. -/
def In (P : Part ι K) : Prop := ∀ i, A i ≤ P.A i ∧ P.A i ≤ P.B i ∧ P.B i ≤ B i

/-- U is a place T in the box with a value that is at most H. -/
def Found : Best ι K → Prop
  | none => True
  | some (H, T) => Within A B T ∧ ∃ y, F.Gives f T y ∧ y ≤ H

/-- y is no more than Eps below the value found, -/
def Near (U : Best ι K) (y : K) : Prop := ∃ H T, U = some (H, T) ∧ H - Eps ≤ y
/-- or a part has one that is no larger. -/
def InPart (P : Part ι K) (y : K) : Prop := ∃ x y', Within P.A P.B x ∧ F.Gives f x y' ∧ y' ≤ y

/-- U' is as good as U or better. -/
def Better (U U' : Best ι K) : Prop := ∀ H T, U = some (H, T) → ∃ H' T', U' = some (H', T') ∧ H' ≤ H
end search

variable {f : Functions K} {F : Prog ι K} {A B : ι → K} {Eps : K}

theorem near_better {U U' : Best ι K} {y : K} (b : Better U U') (h : Near Eps U y) : Near Eps U' y := by
  obtain ⟨H, T, e, l⟩ := h
  obtain ⟨H', T', e', l'⟩ := b H T e
  exact ⟨H', T', e', by grind⟩

theorem better_trans {U V W : Best ι K} (a : Better U V) (b : Better V W) : Better U W := by
  intro H T e
  obtain ⟨H', T', e', l⟩ := a H T e
  obtain ⟨H2, T2, e2, l2⟩ := b H' T' e'
  exact ⟨H2, T2, e2, by grind⟩

/-- What is asked of `ask`: `ends_sound` gives it for every choice of the tools. -/
def Honest (f : Functions K) (F : Prog ι K) (ask : Part ι K → Best ι K → Option (Ends ι K)) : Prop :=
  ∀ P U E, (∀ i, P.A i ≤ P.B i) → ask P U = some E → E.Right f F P

theorem In.within {P : Part ι K} (h : In A B P) {x : ι → K} (hx : Within P.A P.B x) : Within A B x := fun i => by
  have := h i; have := hx i; constructor <;> grind

theorem tried_sound {ask : Part ι K → Best ι K → Option (Ends ι K)} (ha : Honest f F ask) (ro : ∀ x, Within A B x → F.Roots f x) :
    ∀ (Ps : List (Part ι K)) (U : Best ι K), (∀ P ∈ Ps, In A B P) → Found f F A B U →
      Found f F A B (tried ask Ps U).1 ∧ Better U (tried ask Ps U).1 ∧
      (tried ask Ps U).2.map Prod.fst = Ps ∧ ∀ q ∈ (tried ask Ps U).2, ∀ E, q.2 = some E → E.Right f F q.1 := by
  intro Ps
  induction Ps with
  | nil => intro U _ u; exact ⟨u, fun H T e => ⟨H, T, e, by grind⟩, rfl, by intro q hq; cases hq⟩
  | cons P Ps ih =>
    intro U hp u
    have hP := hp P (by simp)
    have o : ∀ i, P.A i ≤ P.B i := fun i => (hP i).2.1
    have inM : Within A B P.mid := hP.within (mid_within o)
    have rest : ∀ P ∈ Ps, In A B P := fun Q hQ => hp Q (by simp [hQ])
    simp only [tried]
    generalize hE : ask P U = E
    have good : ∀ e, E = some e → e.Right f F P := fun e q => ha P U e o (by rw [hE, q])
    -- the new best value
    have step : ∀ U', U' = pick P.mid E U → Found f F A B U' ∧ Better U U' := by
      intro U' e'
      have same : Found f F A B U ∧ Better U U := ⟨u, fun H T e => ⟨H, T, e, by grind⟩⟩
      cases E with
      | none => rw [e']; exact same
      | some e =>
        have g := good e rfl
        have new : Found f F A B (some (e.hi, P.mid)) := by
          obtain ⟨y, hy⟩ := g.value (ro P.mid inM)
          exact ⟨inM, y, hy, g.hi y hy⟩
        cases U with
        | none => rw [e']; exact ⟨new, fun H T q => by cases q⟩
        | some c =>
          obtain ⟨H, T⟩ := c
          simp only [pick] at e'
          split at e'
          · rw [e']; exact ⟨new, fun H' T' q => by cases q; exact ⟨e.hi, P.mid, rfl, by grind⟩⟩
          · rw [e']; exact same
    generalize hU : pick P.mid E U = U'
    have st := step U' hU.symm
    have i := ih U' rest st.1
    refine ⟨i.1, better_trans st.2 i.2.1, by simp [i.2.2.1], ?_⟩
    intro q hq E' e
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact good E' e
    · exact i.2.2.2 q hq E' e

/-- One argument after the other is moved to its side, and no value gets larger. -/
theorem atSides_sound {P : Part ι K} {E : Ends ι K} {I : List ι} (hI : Whole I) (o : ∀ i, P.A i ≤ P.B i) (ro : ∀ x, Within P.A P.B x → F.Roots f x) (g : E.Right f F P) {y : K}
    (h : InPart f F P y) : InPart f F (atSides P E.side) y := by
  have all : ∀ J : List ι, ∃ x y', Within P.A P.B x ∧ (∀ j ∈ J, (atSides P E.side).A j ≤ x j ∧ x j ≤ (atSides P E.side).B j) ∧ F.Gives f x y' ∧ y' ≤ y := by
    intro J
    induction J with
    | nil => obtain ⟨x, y', a, b, c⟩ := h; exact ⟨x, y', a, (fun _ h => by cases h), b, c⟩
    | cons i J ih =>
      obtain ⟨x, y', a, m, b, c⟩ := ih
      have oi := o i
      have move : ∀ d, 0 < E.side i ∧ d = P.A i ∨ E.side i < 0 ∧ d = P.B i →
          ∃ x y', Within P.A P.B x ∧ (∀ j ∈ i :: J, (atSides P E.side).A j ≤ x j ∧ x j ≤ (atSides P E.side).B j) ∧ F.Gives f x y' ∧ y' ≤ y := by
        intro d hd
        obtain ⟨y2, h1, h2⟩ := g.side ro i d hd x a y' b
        refine ⟨set x i d, y2, set_within a (by rcases hd with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> constructor <;> grind), ?_, h1, Std.le_trans h2 c⟩
        intro j hj
        unfold set
        split
        next e =>
          subst e
          unfold atSides; dsimp only
          rcases hd with ⟨n, e⟩ | ⟨n, e⟩
          · rw [e, ite_eq_left n, ite_eq_right (by omega)]; exact ⟨Std.le_refl _, Std.le_refl _⟩
          · rw [e, ite_eq_left n, ite_eq_right (by omega)]; exact ⟨Std.le_refl _, Std.le_refl _⟩
        next e => exact m j ((List.mem_cons.1 hj).resolve_left e)
      rcases Int.lt_trichotomy (E.side i) 0 with n | n | n
      · exact move _ (.inr ⟨n, rfl⟩)
      · refine ⟨x, y', a, fun j hj => ?_, b, c⟩
        rcases List.mem_cons.1 hj with e | hj
        · rw [e]; unfold atSides; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact a i
        · exact m j hj
      · exact move _ (.inl ⟨n, rfl⟩)
  obtain ⟨x, y', _, m, b, c⟩ := all I
  exact ⟨x, y', fun i => m i (hI.2 i), b, c⟩

theorem halve_sound {I : List ι} (hI : Whole I) {which : Part ι K → Option (Ends ι K) → ι} {U : Best ι K} {P : Part ι K} {E : Option (Ends ι K)} (hP : In A B P)
    (ro : ∀ x, Within A B x → F.Roots f x) (g : ∀ e, E = some e → e.Right f F P) :
    (∀ Q ∈ halve which Eps U P E, In A B Q) ∧ ∀ y, InPart f F P y → Near Eps U y ∨ ∃ Q ∈ halve which Eps U P E, InPart f F Q y := by
  unfold halve
  dsimp only
  split
  next c =>
    refine ⟨fun _ hQ => absurd hQ List.not_mem_nil, ?_⟩
    intro y ⟨x, y', hx, hy, l⟩
    left
    obtain ⟨H, T, e, h1, h2, h3⟩ := c
    exact ⟨H, T, h1, by have := (g e h2).lo x hx y' hy; grind⟩
  split
  next c =>
    cases E with
    | none => obtain ⟨i, n, _⟩ := c; exact absurd rfl n
    | some e =>
      refine ⟨fun Q hQ i => ?_, fun y h => .inr ⟨_, List.mem_singleton.mpr rfl, atSides_sound hI (fun i => (hP i).2.1) (fun x hx => ro x (hP.within hx)) (g e rfl) h⟩⟩
      rw [List.mem_singleton.1 hQ]
      have := hP i
      unfold atSides; dsimp only
      split <;> split <;> first | omega | (refine ⟨?_, ?_, ?_⟩ <;> grind)
  split
  next c =>
    refine ⟨fun Q hQ => by rw [List.mem_singleton.1 hQ]; exact hP, ?_⟩
    intro y h
    exact .inr ⟨P, by simp, h⟩
  · generalize which P E = i
    have hi := hP i
    have m : P.A i ≤ P.mid i ∧ P.mid i ≤ P.B i := by unfold Part.mid middle; constructor <;> grind
    refine ⟨?_, ?_⟩
    · intro Q hQ j
      have hj := hP j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl <;> dsimp only <;> unfold set <;> split
      all_goals first | (next e => subst e; refine ⟨?_, ?_, ?_⟩ <;> grind) | exact hj
    · intro y ⟨x, y', hx, hy, l⟩
      right
      rcases Std.le_total (a := x i) (b := P.mid i) with s | s
      · refine ⟨_, List.mem_cons_self, ⟨x, y', fun j => ?_, hy, l⟩⟩
        have := hx j
        dsimp only; unfold set; split
        next e => subst e; exact ⟨this.1, s⟩
        · exact this
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), ⟨x, y', fun j => ?_, hy, l⟩⟩
        have := hx j
        dsimp only; unfold set; split
        next e => subst e; exact ⟨s, this.2⟩
        · exact this

theorem level_sound {I : List ι} (hI : Whole I) {ask : Nat → Part ι K → Best ι K → Option (Ends ι K)} (ha : ∀ d, Honest f F (ask d)) {which : Nat → Part ι K → Option (Ends ι K) → ι}
    (ro : ∀ x, Within A B x → F.Roots f x) (n : Nat) :
    ∀ (d : Nat) (Ps : List (Part ι K)) (U V : Best ι K), (∀ P ∈ Ps, In A B P) → Found f F A B U → level ask which Eps n d Ps U = some V →
      Found f F A B V ∧ Better U V ∧ ∀ P ∈ Ps, ∀ y, InPart f F P y → Near Eps V y := by
  have nil : ∀ {U V : Best ι K}, Found f F A B U → some U = some V →
      Found f F A B V ∧ Better U V ∧ ∀ P ∈ ([] : List (Part ι K)), ∀ y, InPart f F P y → Near Eps V y := by
    intro U V u h
    cases h
    exact ⟨u, fun H T e => ⟨H, T, e, by grind⟩, by intro P hP; cases hP⟩
  induction n with
  | zero =>
    intro d Ps U V hp u h
    cases Ps with
    | nil => unfold level at h; exact nil u h
    | cons P Ps => unfold level at h; cases h
  | succ n ih =>
    intro d Ps U V hp u h
    cases Ps with
    | nil => unfold level at h; exact nil u h
    | cons P Ps =>
      unfold level at h
      dsimp only at h
      have t := tried_sound (ha d) ro (P :: Ps) U hp u
      generalize tried (ask d) (P :: Ps) U = r at *
      obtain ⟨U', Es⟩ := r
      dsimp only at t h
      obtain ⟨t1, t2, t3, t4⟩ := t
      have mem : ∀ q ∈ Es, In A B q.1 := by
        intro q hq
        apply hp; rw [← t3]; exact List.mem_map_of_mem hq
      have half := fun q (hq : q ∈ Es) => halve_sound (Eps := Eps) (which := which d) (U := U') hI (mem q hq) ro (t4 q hq)
      have i := ih _ _ U' V (by
        intro Q hQ
        obtain ⟨q, hq, hQ⟩ := List.mem_flatMap.mp hQ
        exact (half q hq).1 Q hQ) t1 h
      refine ⟨i.1, better_trans t2 i.2.1, ?_⟩
      intro Q hQ y hy
      rw [← t3] at hQ
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
      rcases (half q hq).2 y hy with k | ⟨Q', h1, h2⟩
      · exact near_better i.2.1 k
      · exact i.2.2 Q' (List.mem_flatMap.mpr ⟨q, hq, h1⟩) y h2

/-- `least_in` and `least_on`, where Lo = H - Eps: Lo is not above any value of F in the box, and one in T is at most Lo + Eps. -/
theorem least_on_right {I : List ι} (hI : Whole I) {ask : Nat → Part ι K → Best ι K → Option (Ends ι K)} (ha : ∀ d, Honest f F (ask d)) {which : Nat → Part ι K → Option (Ends ι K) → ι}
    (ro : ∀ x, Within A B x → F.Roots f x) {n : Nat} {H : K} {T : ι → K} (o : ∀ i, A i ≤ B i) (h : level ask which Eps n 0 [⟨A, B⟩] none = some (some (H, T))) :
    (∀ x, Within A B x → ∀ y, F.Gives f x y → H - Eps ≤ y) ∧ Within A B T ∧ ∃ y, F.Gives f T y ∧ y ≤ H := by
  have s := level_sound hI ha ro n 0 _ none _ (by
    intro P hP i; rw [List.mem_singleton.1 hP]; exact ⟨Std.le_refl _, o i, Std.le_refl _⟩) trivial h
  refine ⟨?_, s.1⟩
  intro x hx y hy
  obtain ⟨H', T', e, l⟩ := s.2.2 _ (List.mem_singleton.mpr rfl) y ⟨x, y, hx, hy, by grind⟩
  cases e
  exact l

/-- So H - Eps / 2, which `least` and `least_over` give to `limit`, is no further than Eps / 2 from the least value v. -/
theorem least_right {I : List ι} (hI : Whole I) {ask : Nat → Part ι K → Best ι K → Option (Ends ι K)} (ha : ∀ d, Honest f F (ask d)) {which : Nat → Part ι K → Option (Ends ι K) → ι}
    (ro : ∀ x, Within A B x → F.Roots f x) {n : Nat} {H : K} {T : ι → K} (o : ∀ i, A i ≤ B i) (h : level ask which Eps n 0 [⟨A, B⟩] none = some (some (H, T)))
    {v : K} (taken : ∃ x, Within A B x ∧ F.Gives f x v) (below : ∀ x, Within A B x → ∀ y, F.Gives f x y → v ≤ y) :
    -(Eps / 2) ≤ v - (H - Eps + Eps / 2) ∧ v - (H - Eps + Eps / 2) ≤ Eps / 2 := by
  have s := least_on_right hI ha ro o h
  obtain ⟨x, hx, hv⟩ := taken
  have l := s.1 x hx v hv
  obtain ⟨y, hy, u⟩ := s.2.2
  have := below T s.2.1 y hy
  constructor <;> grind

end
end Edoxa.Box
