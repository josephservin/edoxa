/-
`precise_pi` (lib/precise_reals.edoxa: precise_pi, pi_near).

From some y near pi, the library computes u = sin y / -cos y, the tangent of pi - y, and pi is y + u, wrong by at most |u|^3 (`arctan_step`).
Nothing is assumed of y, which comes from the same function with a third of the bits, or from a constant: that 0 < y < 7 and cos y < 0 is tested.

* `pi_sound`     **if `precise_pi` gives a ball, then pi is in it**
* `pi_unique`    no other number is meant: `IsPi` holds for one at most

Assumed: sine and cosine as in Trig.lean (`IsTrig`), and a number with sin p = 0, cos p < 0 and 3 <= p <= 4 (`IsPi`).
-/
import EdoxaProofs.Arctan
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- pi * 2^100, about (`pi_100`). -/
def pi100 : Int := 3982441812995697363688351113952

/-- One step from y towards pi. -/
def piStep (y : Ball) (q : Int) : Result Ball := do
  let t ← sinCos y q
  if (← below (lit 0) y q) && (← below y (lit 7) q) && (← below t.2 (lit 0) q) then turnedOn y t.1 (neg t.2) q
  else .error .tooFew

/-- `pi_near`, where q is the precision. -/
def piNear (w : Nat) (q : Int) : Result Ball :=
  if w < 280 then piStep { m := pi100, r := 0, e := -100 } q
  else do
    let b ← piNear (w / 3 + 2) ((w / 3 : Nat) + 12)
    piStep { b with r := 0 } q
termination_by w

/-- `precise_pi`. -/
def precisePi (p : Int) : Result Ball := do
  add (← piNear (p + 2 * len p.toNat + 8).toNat (p + 2 * len p.toNat + 8)) (lit 0) p

/-! ### The number -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

variable {sn cs : K → K}

/-- What is assumed of pi. -/
structure IsPi (sn cs : K → K) (p : K) : Prop where
  sin : sn p = 0
  cos : cs p < 0
  low : 3 ≤ p
  high : p ≤ 4

theorem cos_pi (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) : cs p = -1 := by
  have s := squares h p
  have a := hp.sin
  have b := hp.cos
  rw [a] at s
  have : (cs p - 1) * (cs p + 1) = 0 := by grind
  grind

/-- Turned back by y from half a turn. -/
theorem from_pi (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) (y : K) : sn (p + -y) = sn y ∧ cs (p + -y) = -cs y := by
  have c := cos_pi h hp
  rw [h.addS, h.addC, h.odd, h.even, hp.sin, c]
  constructor <;> grind

theorem pi_unique (h : IsTrig sn cs) {p r : K} (hp : IsPi sn cs p) (hr : IsPi sn cs r) : p = r := by
  have a := from_pi h hp r
  have c := cos_pi h hr
  rw [hr.sin, c] at a
  have p1 := hp.low
  have p2 := hp.high
  have r1 := hr.low
  have r2 := hr.high
  have := arctan_step h (v := p + -r) (u := 0) (t := 0) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  grind

/-! ### The balls -/

theorem piStep_sound (h : IsTrig sn cs) {p y : K} (hp : IsPi sn cs p) {b c : Ball} {q : Int} (hq : 0 < q) (hy : Holds y b)
    (r : piStep b q = .ok c) : Holds p c := by
  unfold piStep at r
  replace ⟨t, ht, r⟩ := bind_ok r
  replace ⟨b1, hb1, r⟩ := bind_ok r
  replace ⟨b2, hb2, r⟩ := bind_ok r
  replace ⟨b3, hb3, r⟩ := bind_ok r
  split at r
  case isFalse => cases r
  next all =>
  simp only [Bool.and_eq_true] at all
  rw [all.1.1] at hb1
  rw [all.1.2] at hb2
  rw [all.2] at hb3
  have ht := sinCos_sound h hq hy ht
  have y0 := below_sound (lit_sound 0) hy hb1
  have y7 := below_sound hy (lit_sound 7) hb2
  have c0 := below_sound ht.2 (lit_sound 0) hb3
  simp only [ite_true] at y0 y7 c0
  rw [Ring.intCast_zero] at y0 c0
  rw [show ((7 : Int) : K) = 7 from Ring.intCast_ofNat 7] at y7
  have f := from_pi h hp y
  have p1 := hp.low
  have p2 := hp.high
  have := turnedOn_sound h (v := p + -y) (n := sn y) (d := -cs y) (by grind) (by grind) (by rw [f.2]; grind) (by rw [f.1, f.2]; grind)
    hy ht.1 (neg_sound ht.2) r
  rwa [show y + (p + -y) = p by grind] at this

theorem piNear_sound (h : IsTrig sn cs) {p : K} (hp : IsPi sn cs p) {c : Ball} (w : Nat) {q : Int} (hq : 0 < q)
    (r : piNear w q = .ok c) : Holds p c := by
  unfold piNear at r
  split at r
  · exact piStep_sound h hp hq point r
  · obtain ⟨b, _, r⟩ := bind_ok r
    exact piStep_sound h hp hq (point (n := b.m) (e := b.e)) r

/-- **The ball of `precise_pi` holds pi.** -/
theorem pi_sound (h : IsTrig sn cs) {x : K} (hx : IsPi sn cs x) {p : Int} (hp : 0 < p) {c : Ball} (r : precisePi p = .ok c) : Holds x c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (piNear_sound h hx _ (by have := len_nonneg p.toNat; omega) hz) (lit_sound 0) r
  rwa [Ring.intCast_zero, show x + 0 = x by grind] at this

end
end Edoxa.Ball
