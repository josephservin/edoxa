/-
A `tail` of a `tail` is one `tail` (lib/creals.edoxa, tail_of): the inner one cuts off only what the outer one cuts off as well.

* `tail_tail`      the number is the same: tail [c, d] (tail [a, b] x) = tail [cons [a, b] c, cons [a, b] d] x, if [c, d] lies in [-1, 1]
* `tail_tail_ask`  the one asks for no more than the two: what t has said to the two is enough for the one, with the same answer
-/
import EdoxaProofs.Lrt
namespace Edoxa.Lrt
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {L : Prop} {σ : Choice K}

theorem cut_id {x : K} (h1 : -1 ≤ x) (h2 : x ≤ 1) : cut x = x := by unfold cut; grind
theorem cut_low {x : K} (h : x ≤ -1) : cut x = -1 := by unfold cut; grind
theorem cut_high {x : K} (h : 1 ≤ x) : cut x = 1 := by unfold cut; grind

theorem part_lt {a b c d : K} (hab : a < b) (h1 : -1 ≤ c) (h : c < d) (h2 : d ≤ 1) : consOf a b c < consOf a b d := by
  have := OrderedRing.mul_pos (show 0 < b - a by grind) (show 0 < d - c by grind)
  simp only [consOf, cut_id h1 (show c ≤ 1 by grind), cut_id (show -1 ≤ d by grind) h2]
  grind

theorem tail_tail {a b c d : K} (hab : a < b) (h1 : -1 ≤ c) (h : c < d) (h2 : d ≤ 1) (x : K) :
    tailOf c d (tailOf a b x) = tailOf (consOf a b c) (consOf a b d) x := by
  have b0 : b - a ≠ 0 := by grind
  have d0 : d - c ≠ 0 := by grind
  have dp : 0 < d - c := by grind
  have e : (2 * x - consOf a b c - consOf a b d) / (consOf a b d - consOf a b c) = (2 * ((2 * x - a - b) / (b - a)) - c - d) / (d - c) := by
    simp only [consOf, cut_id h1 (show c ≤ 1 by grind), cut_id (show -1 ≤ d by grind) h2]
    have : (b - a) * (d - c) ≠ 0 := by
      intro z; have := OrderedRing.mul_pos (show 0 < b - a by grind) dp; grind
    grind
  simp only [tailOf, e]
  generalize (2 * x - a - b) / (b - a) = u
  have low : (2 * (-1) - c - d) / (d - c) ≤ -1 := by
    have := div_mono dp (show 2 * (-1) - c - d ≤ -1 * (d - c) by grind)
    have : -1 * (d - c) / (d - c) = -1 := by grind
    grind
  have high : 1 ≤ (2 * 1 - c - d) / (d - c) := by
    have := div_mono dp (show 1 * (d - c) ≤ 2 * 1 - c - d by grind)
    have : 1 * (d - c) / (d - c) = 1 := by grind
    grind
  by_cases k : u < -1
  · have := div_mono dp (show 2 * u - c - d ≤ 2 * (-1) - c - d by grind)
    rw [cut_low (show u ≤ -1 by grind), cut_low low, cut_low (by grind)]
  · by_cases k' : 1 < u
    · have := div_mono dp (show 2 * 1 - c - d ≤ 2 * u - c - d by grind)
      rw [cut_high (show 1 ≤ u by grind), cut_high high, cut_high (by grind)]
    · rw [cut_id (show -1 ≤ u by grind) (by grind)]

/-- An answer of a `tail` comes from one of its part, asked for at some ε. -/
theorem tail_from' {ε p ρ a b t u} {J : Ival K} : Ask L σ ε p ρ u J → u = .tail a b t →
    ∃ δ I, a < b ∧ Ask L σ δ (0 :: p) ρ t I ∧ J = I.map (tailOf a b) ∧ J.hi - J.lo ≤ ε
  | .kept r h, e => by
      obtain ⟨δ, I, ab, i, e, w⟩ := tail_from' r e
      exact ⟨δ, I, ab, i, e, by grind⟩
  | .tail ab r w, rfl => ⟨_, _, ab, r, rfl, w⟩
  | .head h _, e => by subst e; cases h
theorem tail_from {ε p ρ a b t} {J : Ival K} (r : Ask L σ ε p ρ (.tail a b t) J) :
    ∃ δ I, a < b ∧ Ask L σ δ (0 :: p) ρ t I ∧ J = I.map (tailOf a b) ∧ J.hi - J.lo ≤ ε := tail_from' r rfl

theorem tail_tail_ask {ε p ρ a b c d t} {J : Ival K} (h1 : -1 ≤ c) (h2 : d ≤ 1) (r : Ask L σ ε p ρ (.tail c d (.tail a b t)) J) :
    ∃ δ I, Ask L σ δ (0 :: 0 :: p) ρ t I ∧ Ask L σ ε (0 :: p) ρ (.tail (consOf a b c) (consOf a b d) t) J := by
  obtain ⟨_, _, cd, r1, e1, w⟩ := tail_from r
  obtain ⟨δ, I, ab, i, e2, _⟩ := tail_from r1
  have e : J = I.map (tailOf (consOf a b c) (consOf a b d)) := by
    rw [e1, e2]; simp only [Ival.map, tail_tail ab h1 cd h2]
  refine ⟨δ, I, i, ?_⟩
  rw [e] at w ⊢
  exact .tail (part_lt ab h1 cd h2) i w
end

/-- That [c, d] lies in [-1, 1] is needed: with [0, 1] and [0, 2], 2 becomes 0, and at once it would become 1. -/
theorem part_needed : tailOf (0 : Rat) 2 (tailOf 0 1 2) = 0 ∧ tailOf (0 : Rat) 2 ((2 * 2 - 0 - 1) / (1 - 0)) = 1 := by
  constructor <;> (unfold tailOf cut; grind)

end Edoxa.Lrt
