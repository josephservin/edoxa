/-
The search of `least_in` ends (`least_ends`; Box.lean has that its answers are right), and so those of `least_on`, `least` and `least_over`.

If it did not, there would be a part on every level, and so a part, a half of it, a half of this, and so on, all kept (`deep_path`). Every eighth cut is through
the widest interval. Instead of a cut there may be a step that leaves of some interval only one end, but not more often than there are arguments. So these parts
shrink to a place x too (`widths_least`). There both bounds of a part, the one for all of it and the one for its middle, come as close as one likes to
values of F x (`ends_tends`). But no value found is better than the best one, so a part is dropped as soon as its bounds are no more than Eps apart.

Asked for, in each place x of the box: F has a value there, also by an answer whose bound is met exactly (`Safe`), and two values that F x may have in this way
are less than Eps apart. `least` and `least_over` want an F with one value for each x, and then only the exact bounds have to be looked at.
Without tests it is enough that F has a value everywhere (`least_formula_ends`).
Assumed, as in BoxEnds.lean: numbers as the real ones, and tools whose errors go to 0 with the level. So `level` in edoxac/lib/creals.edoxa takes more
bits on deeper levels, whether the value in the middle asks for them or not. Not covered: its limits, on the depth and on the number of parts.
-/
import EdoxaProofs.BoxEnds
namespace Edoxa.Box
open Lean.Grind Edoxa.Ball

/-! ### A search that does not end goes on below some part, for ever -/

section
variable {α : Type} (T : Nat → List α) (R : Nat → α → α → Prop)

/-- Below a, which is on the level d, there are m more. -/
def Deep : Nat → Nat → α → Prop
  | 0, d, a => a ∈ T d
  | m + 1, d, a => a ∈ T d ∧ ∃ b, R d a b ∧ Deep m (d + 1) b

variable {T R}
theorem deep_mem {m d : Nat} {a : α} (h : Deep T R m d a) : a ∈ T d := by
  cases m with
  | zero => exact h
  | succ m => exact h.1
theorem deep_less {m : Nat} : ∀ {d : Nat} {a : α}, Deep T R (m + 1) d a → Deep T R m d a := by
  induction m with
  | zero => intro d a h; exact h.1
  | succ m ih => intro d a ⟨h, b, r, q⟩; exact ⟨h, b, r, ih q⟩
theorem deep_le {m n d : Nat} {a : α} (l : m ≤ n) (h : Deep T R n d a) : Deep T R m d a := by
  induction n with
  | zero => rwa [show m = 0 by omega]
  | succ n ih => rcases Nat.lt_or_ge n m with q | q
                 · rwa [show m = n + 1 by omega]
                 · exact ih q (deep_less h)

/-- One of finitely many is right for all m, if one is for each. -/
theorem one_for_all {p : Nat → α → Prop} (less : ∀ {m n a}, m ≤ n → p n a → p m a) : ∀ L : List α, (∀ m, ∃ a ∈ L, p m a) → ∃ a ∈ L, ∀ m, p m a := by
  intro L
  induction L with
  | nil => intro h; obtain ⟨a, h, _⟩ := h 0; cases h
  | cons a L ih =>
    intro h
    by_cases c : ∀ m, p m a
    · exact ⟨a, List.mem_cons_self, c⟩
    · obtain ⟨k, c⟩ := Classical.not_forall.1 c
      obtain ⟨b, hb, q⟩ := ih fun m => by
        obtain ⟨b, hb, q⟩ := h (max m k)
        rcases List.mem_cons.1 hb with e | hb
        · rw [e] at q; exact absurd (less (by omega) q) c
        · exact ⟨b, hb, less (by omega) q⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, q⟩

theorem deep_path (some : ∀ d, T d ≠ []) (up : ∀ d, ∀ b ∈ T (d + 1), ∃ a ∈ T d, R d a b) : ∃ q : Nat → α, ∀ d, q d ∈ T d ∧ R d (q d) (q (d + 1)) := by
  have all : ∀ m d, ∃ a ∈ T d, Deep T R m d a := by
    intro m
    induction m with
    | zero => intro d; obtain ⟨a, h⟩ := List.exists_mem_of_ne_nil _ (some d); exact ⟨a, h, h⟩
    | succ m ih =>
      intro d
      obtain ⟨b, hb, q⟩ := ih (d + 1)
      obtain ⟨a, ha, r⟩ := up d b hb
      exact ⟨a, ha, ha, b, r, q⟩
  have next : ∀ d a, (∀ m, Deep T R m d a) → ∃ b, R d a b ∧ ∀ m, Deep T R m (d + 1) b := by
    intro d a h
    obtain ⟨b, _, q⟩ := one_for_all (p := fun m b => R d a b ∧ Deep T R m (d + 1) b) (fun l h => ⟨h.1, deep_le l h.2⟩) (T (d + 1)) fun m => by
      obtain ⟨_, b, r, q⟩ := h (m + 1)
      exact ⟨b, deep_mem q, r, q⟩
    exact ⟨b, (q 0).1, fun m => (q m).2⟩
  obtain ⟨a, _, h0⟩ := one_for_all (p := fun m a => Deep T R m 0 a) deep_le (T 0) fun m => all m 0
  let S (d : Nat) := { a : α // ∀ m, Deep T R m d a }
  let go (d : Nat) (s : S d) : S (d + 1) := ⟨Classical.choose (next d s.1 s.2), (Classical.choose_spec (next d s.1 s.2)).2⟩
  let q (d : Nat) : S d := Nat.rec (motive := S) ⟨a, h0⟩ go d
  exact ⟨fun d => (q d).1, fun d => ⟨(q d).2 0, (Classical.choose_spec (next d (q d).1 (q d).2)).1⟩⟩
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
open Classical

/-! ### Both bounds come close to values of F in x -/

section
variable {ι : Type} [Inhabited ι] {f : Functions K} (r : f.Right) {w : Nat → Tools K} (ex : Exact w f) (hw : ∀ k, (w k).Right f)
variable {P : Nat → Part ι K} {x : ι → K} (sh : Shrinks (fun k => (P k).A) (fun k => (P k).B) (fun k => (P k).mid) x)

include r ex hw sh in
theorem ends_tends {I : List ι} (hI : Whole I) (F : Prog ι K) : F.Ordered → F.Safe f x →
    ∃ b t, F.Might f x b ∧ F.Might f x t ∧ ∀ ε, 0 < ε → Ev fun k => ∃ E, ends (w k) I (P k) F = some E ∧ b - ε ≤ E.lo ∧ E.hi ≤ t + ε := by
  induction F with
  | ret e =>
    intro _ d
    obtain ⟨v, c, h, cv, cc⟩ := walk_tends r ex hw (arg := fun k => argument (w k) (P k).A (P k).B (P k).mid) (x := x)
      (fun i => ⟨(ex.num (sh.a i)).1, (ex.num (sh.b i)).2⟩) (fun i => ex.num (sh.m i)) (fun k i => argument_has (hw k) (sh.on k) i) e d
    refine ⟨_, _, rfl, rfl, fun ε e0 => ((h.and (cv.1 ε e0)).and (cc.2 ε e0)).imp fun k ⟨⟨⟨z, h, e1, e2⟩, l⟩, u⟩ => ?_⟩
    refine ⟨_, by simp only [ends, h, Option.map_some]; rfl, ?_, ?_⟩
    · have := (narrow_within (w k) I z (argument (w k) (P k).A (P k).B (P k).mid)).1
      rw [e1] at this; unfold Close at l; dsimp only; grind
    · rw [e2]; unfold Close at u; dsimp only; grind
  | test l u e p q ihp ihq =>
    intro o d
    have g := answers_tends r ex hw sh I (L := l) (R := u) d.1
    have lu := o.1
    have sound := fun k {s} (h1 : answers (w k) I (P k).A (P k).B (P k).mid l u e = some s) => (answers_sound r (hw k) hI (sh.mid k) h1 (sh.on k) (defined_roots e d.1)).2
    rcases (show e.value f x < l ∨ u < e.value f x ∨ l ≤ e.value f x ∧ e.value f x ≤ u by grind) with c | c | c
    · obtain ⟨b, t, hb, ht, h⟩ := ihp o.2.1 (d.2.1 (by grind))
      refine ⟨b, t, .inl ⟨by grind, hb⟩, .inl ⟨by grind, ht⟩, fun ε e0 => (g.and (h ε e0)).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_⟩
      simp only [ends, h1]
      rw [ite_eq_left ⟨h2.left (by grind), h2.noRight c⟩]; exact h3
    · obtain ⟨b, t, hb, ht, h⟩ := ihq o.2.2 (d.2.2 (by grind))
      refine ⟨b, t, .inr ⟨by grind, hb⟩, .inr ⟨by grind, ht⟩, fun ε e0 => (g.and (h ε e0)).imp fun k ⟨⟨s, h1, h2⟩, h3⟩ => ?_⟩
      have n : s.left ≠ true := fun t => by have := (sound k h1).left t; grind
      simp only [ends, h1]
      rw [ite_eq_right fun t => n t.1, ite_eq_left ⟨h2.right (by grind), h2.noLeft c⟩]; exact h3
    · obtain ⟨b, t, hb, ht, h⟩ := ihp o.2.1 (d.2.1 c.2)
      obtain ⟨b', t', hb', ht', h'⟩ := ihq o.2.2 (d.2.2 c.1)
      have lb := least_le b b'
      have gt := le_greatest t t'
      refine ⟨least b b', greatest t t', ?_, ?_, fun ε e0 => (g.and ((h ε e0).and (h' ε e0))).imp fun k ⟨⟨s, h1, h2⟩, ⟨E, h3, h4, h5⟩, E', h3', h4', h5'⟩ => ?_⟩
      · rcases lb.2.2 with q | q <;> rw [q]
        · exact .inl ⟨c.2, hb⟩
        · exact .inr ⟨c.1, hb'⟩
      · have : greatest t t' = t ∨ greatest t t' = t' := by unfold greatest; split <;> simp
        rcases this with q | q <;> rw [q]
        · exact .inl ⟨c.2, ht⟩
        · exact .inr ⟨c.1, ht'⟩
      · have some : s.left = true ∨ s.right = true := by
          rcases (show e.value f x < u ∨ l < e.value f x by grind) with t | t
          · exact .inl (h2.left t)
          · exact .inr (h2.right t)
        simp only [ends, h1]
        split
        · exact ⟨E, h3, by grind, by grind⟩
        split
        · exact ⟨E', h3', by grind, by grind⟩
        first | rw [ite_eq_left some, h3, h3'] | rw [h3, h3']
        have a := least_le E.lo E'.lo
        have a' := le_greatest E.hi E'.hi
        refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
        · rcases a.2.2 with q | q <;> rw [q] <;> grind
        · have : greatest E.hi E'.hi = E.hi ∨ greatest E.hi E'.hi = E'.hi := by unfold greatest; split <;> simp
          rcases this with q | q <;> rw [q] <;> grind
end

/-! ### The parts shrink -/

section
variable {ι : Type}

/-- As `widths_small`. But a step may also, in place of a cut, leave nothing of some intervals that were not a place yet. -/
theorem widths_least (ar : Archimedean K) {I : List ι} (hI : Whole I) {W : Nat → ι → K} (pos : ∀ k i, 0 ≤ W k i) {c : Nat → ι}
    (step : ∀ k, (∀ j, W (k + 1) j = if j = c k then W k j / 2 else W k j) ∨ (∀ i, W k i = 0) ∧ W (k + 1) = W k ∨
      (∀ j, W (k + 1) j ≤ W k j) ∧ ∃ j, 0 < W k j ∧ W (k + 1) j = 0)
    (fair : ∀ n, ∃ k, n ≤ k ∧ ∀ i, W k i ≤ W k (c k)) (i : ι) : Tends (fun k => W k i) 0 := by
  have down1 : ∀ i k, W (k + 1) i ≤ W k i := by
    intro i k
    have := pos k i
    rcases step k with h | h | h
    · rw [h]; split <;> grind
    · rw [h.2]; exact Std.le_refl _
    · exact h.1 i
  have down : ∀ i k m, W (k + m) i ≤ W k i := by
    intro i k m
    induction m with
    | zero => exact Std.le_refl _
    | succ m ih => have := down1 i (k + m); rw [show k + (m + 1) = k + m + 1 by omega]; grind
  intro ε e0
  refine Classical.byContradiction fun no => ?_
  have big : ∀ k, ε ≤ W k i := by
    intro k
    refine Classical.byContradiction fun h => no ⟨k, fun n hn => ?_⟩
    have := down i k (n - k)
    rw [show k + (n - k) = n by omega] at this
    have := pos n i
    unfold Close; constructor <;> grind
  -- an interval that is not a place counts for eps / 2 more; so each step that leaves nothing of one makes the sum smaller by that, as each fair cut does
  let V : Nat → ι → K := fun k j => W k j + if 0 < W k j then ε / 2 else 0
  have V0 : ∀ k j, 0 ≤ V k j := by intro k j; have := pos k j; dsimp only [V]; split <;> grind
  have V1 : ∀ k j, V (k + 1) j ≤ V k j := by
    intro k j; have := pos k j; have := pos (k + 1) j; have := down1 j k
    dsimp only [V]; split <;> split <;> grind
  have sum_le : ∀ (I : List ι) {u v : ι → K}, (∀ j, u j ≤ v j) → dot I u (fun _ => 1) ≤ dot I v (fun _ => 1) := by
    intro I u v h
    induction I with
    | nil => exact Std.le_refl _
    | cons j I ih => simp only [dot]; have := h j; grind
  have sum_lt : ∀ {u v : ι → K} (j : ι), (∀ j, u j ≤ v j) → u j + ε / 2 ≤ v j → dot I u (fun _ => 1) + ε / 2 ≤ dot I v (fun _ => 1) := by
    intro u v j h l
    have := sum_le I (u := fun n => 1 * u n + (ε / 2) * (if n = j then 1 else 0)) (v := v) fun n => by
      split
      next e => subst e; grind
      · have := h n; grind
    rw [dot_two, dot_unit hI.1 (hI.2 _)] at this; grind
  have sum0 : ∀ k, 0 ≤ dot I (V k) (fun _ => 1) := by
    intro k
    have z := sum_le I (V0 k)
    rw [dot_zero] at z; exact z
  have fall : ∀ m : Nat, ∃ k, dot I (V k) (fun _ => 1) + ((m : Int) : K) * (ε / 2) ≤ dot I (V 0) (fun _ => 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero]; grind⟩
    | succ m ih =>
      obtain ⟨k, h⟩ := ih
      obtain ⟨n, hn, wd⟩ := fair k
      refine ⟨n + 1, ?_⟩
      have less : ∀ d, dot I (V (k + d)) (fun _ => 1) ≤ dot I (V k) (fun _ => 1) := by
        intro d
        induction d with
        | zero => exact Std.le_refl _
        | succ d ih => exact Std.le_trans (sum_le I (V1 (k + d))) ih
      have l := less (n - k)
      rw [show k + (n - k) = n by omega] at l
      have b := big n
      have s : dot I (V (n + 1)) (fun _ => 1) + ε / 2 ≤ dot I (V n) (fun _ => 1) := by
        rcases step n with q | q | q
        · refine sum_lt (c n) (V1 n) ?_
          have a := wd i
          have e := q (c n)
          rw [ite_eq_left rfl] at e
          dsimp only [V]; rw [e, ite_eq_left (show 0 < W n (c n) by grind), ite_eq_left (show 0 < W n (c n) / 2 by grind)]; grind
        · have := q.1 i; grind
        · obtain ⟨j, p, z⟩ := q.2
          refine sum_lt j (V1 n) ?_
          dsimp only [V]; rw [z, ite_eq_left p, ite_eq_right (by grind)]; grind
      have q : (((m + 1 : Nat) : Int) : K) = ((m : Int) : K) + 1 := by rw [Int.natCast_add, Ring.intCast_add]; exact congrArg _ Ring.intCast_one
      rw [q]; grind
  obtain ⟨n, hn⟩ := ar (dot I (V 0) (fun _ => 1) / (ε / 2) + 1)
  obtain ⟨k, hk⟩ := fall (2 ^ n)
  have := sum0 k
  have q : (((2 ^ n : Nat) : Int) : K) = 2 ^ n := by
    clear hk hn
    induction n with
    | zero => rw [Nat.pow_zero, Semiring.pow_zero]; exact Ring.intCast_one
    | succ n ih => rw [Nat.pow_succ, Semiring.pow_succ, Int.natCast_mul, Ring.intCast_mul, ih]; exact congrArg _ (by grind)
  rw [q] at hk
  generalize (2 : K) ^ n = t at hk hn
  generalize dot I (V 0) (fun _ => 1) = s at hk hn
  generalize dot I (V k) (fun _ => 1) = u at hk this
  have e : s / (ε / 2) * (ε / 2) = s := by rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm (ε / 2)⁻¹, Field.mul_inv_cancel (by grind)]; grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hn (show 0 ≤ ε / 2 by grind)
  grind

/-! ### The search -/

variable [Inhabited ι]

variable {ask : Nat → Part ι K → Best ι K → Option (Ends ι K)} {which : Nat → Part ι K → Option (Ends ι K) → ι} {Eps : K}

/-- The parts of each level, and the best value found before. -/
noncomputable def levels (ask : Nat → Part ι K → Best ι K → Option (Ends ι K)) (which : Nat → Part ι K → Option (Ends ι K) → ι) (Eps : K) (P : Part ι K) : Nat → List (Part ι K) × Best ι K
  | 0 => ([P], none)
  | d + 1 =>
    let S := levels ask which Eps P d
    let t := tried (ask d) S.1 S.2
    (t.2.flatMap fun (P, E) => halve (which d) Eps t.1 P E, t.1)

/-- Without an answer there are parts on every level. -/
theorem levels_some {P : Part ι K} (no : ∀ n, level ask which Eps n 0 [P] none = none) (d : Nat) : (levels ask which Eps P d).1 ≠ [] ∧
    ∀ n, level ask which Eps n d (levels ask which Eps P d).1 (levels ask which Eps P d).2 = none := by
  have some_of : ∀ {d Ps U}, (∀ n, level ask which Eps n d Ps U = none) → Ps ≠ [] := by
    intro d Ps U h e; have := h 0; rw [e] at this; unfold level at this; cases this
  induction d with
  | zero => exact ⟨by simp [levels], no⟩
  | succ d ih =>
    have h : ∀ n, level ask which Eps n (d + 1) (levels ask which Eps P (d + 1)).1 (levels ask which Eps P (d + 1)).2 = none := by
      intro n
      have h := ih.2 (n + 1)
      obtain ⟨Q, Qs, e⟩ := List.exists_cons_of_ne_nil ih.1
      rw [e] at h
      unfold level at h
      dsimp only at h
      rw [← e] at h
      exact h
    exact ⟨some_of h, h⟩

theorem better_refl (U : Best ι K) : Better U U := fun H T e => ⟨H, T, e, Std.le_refl _⟩
theorem pick_better (M : ι → K) (E : Option (Ends ι K)) (U : Best ι K) : Better U (pick M E U) := by
  cases E with
  | none => exact better_refl U
  | some e =>
    cases U with
    | none => intro H T q; cases q
    | some c =>
      obtain ⟨H, T⟩ := c
      intro H' T' q
      cases q
      simp only [pick]
      split
      · exact ⟨_, _, rfl, by grind⟩
      · exact ⟨_, _, rfl, Std.le_refl _⟩
theorem tried_better (ask : Part ι K → Best ι K → Option (Ends ι K)) (Ps : List (Part ι K)) : ∀ U, Better U (tried ask Ps U).1 := by
  induction Ps with
  | nil => exact better_refl
  | cons P Ps ih => exact fun U => better_trans (pick_better _ _ _) (ih _)
/-- No part has a better value in its middle than the best one. -/
theorem tried_best (ask : Part ι K → Best ι K → Option (Ends ι K)) (Ps : List (Part ι K)) : ∀ U, ∀ q ∈ (tried ask Ps U).2,
    (∃ V, q.2 = ask q.1 V) ∧ ∀ e, q.2 = some e → ∃ H T, (tried ask Ps U).1 = some (H, T) ∧ H ≤ e.hi := by
  induction Ps with
  | nil => intro U q hq; cases hq
  | cons P Ps ih =>
    intro U q hq
    simp only [tried, List.mem_cons] at hq ⊢
    rcases hq with rfl | hq
    · refine ⟨⟨U, rfl⟩, fun e h => ?_⟩
      dsimp only at h
      have b := tried_better ask Ps (pick P.mid (ask P U) U)
      rw [h] at b ⊢
      have : ∃ H T, pick P.mid (some e) U = some (H, T) ∧ H ≤ e.hi := by
        cases U with
        | none => exact ⟨_, _, rfl, Std.le_refl _⟩
        | some c =>
          obtain ⟨H, T⟩ := c
          simp only [pick]
          split
          · exact ⟨_, _, rfl, Std.le_refl _⟩
          · exact ⟨_, _, rfl, by grind⟩
      obtain ⟨H, T, h1, l⟩ := this
      obtain ⟨H', T', h2, l'⟩ := b H T h1
      exact ⟨H', T', h2, Std.le_trans l' l⟩
    · exact ih _ q hq
theorem tried_parts (ask : Part ι K → Best ι K → Option (Ends ι K)) (Ps : List (Part ι K)) : ∀ U, (tried ask Ps U).2.map Prod.fst = Ps := by
  induction Ps with
  | nil => intro U; rfl
  | cons P Ps ih => intro U; simp only [tried, List.map_cons, ih]

/-- What is left of a part that is kept. -/
inductive Half (i : ι) (P : Part ι K) : Part ι K → Prop
  | whole (h : ∀ i, P.A i = P.B i) : Half i P P
  | sides {side : ι → Int} {j : ι} (s : side j ≠ 0) (l : P.A j < P.B j) : Half i P (atSides P side)
  | lower : Half i P ⟨P.A, set P.B i (P.mid i)⟩
  | upper : Half i P ⟨set P.A i (P.mid i), P.B⟩

theorem halve_cases {wh : Part ι K → Option (Ends ι K) → ι} {U : Best ι K} {P Q : Part ι K} {E : Option (Ends ι K)} (h : Q ∈ halve wh Eps U P E) :
    ¬ Past Eps U E ∧ Half (wh P E) P Q := by
  unfold halve at h
  dsimp only at h
  split at h
  · cases h
  next c =>
  refine ⟨c, ?_⟩
  split at h
  next q => rw [List.mem_singleton.1 h]; obtain ⟨j, s, l⟩ := q; exact .sides s l
  split at h
  next q => rw [List.mem_singleton.1 h]; exact .whole q
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .lower
    · exact .upper

theorem Half.within {i : ι} {P Q : Part ι K} (h : Half i P Q) (o : ∀ j, P.A j ≤ P.B j) (j : ι) : P.A j ≤ Q.A j ∧ Q.A j ≤ Q.B j ∧ Q.B j ≤ P.B j := by
  have oj := o j
  have m : P.A i ≤ P.mid i ∧ P.mid i ≤ P.B i := by have := o i; unfold Part.mid middle; constructor <;> grind
  cases h with
  | whole _ => exact ⟨Std.le_refl _, oj, Std.le_refl _⟩
  | sides _ _ => unfold atSides; dsimp only; split <;> split <;> first | omega | (refine ⟨?_, ?_, ?_⟩ <;> grind)
  | lower => dsimp only; unfold set; split
             · next e => subst e; refine ⟨?_, ?_, ?_⟩ <;> grind
             · refine ⟨?_, ?_, ?_⟩ <;> grind
  | upper => dsimp only; unfold set; split
             · next e => subst e; refine ⟨?_, ?_, ?_⟩ <;> grind
             · refine ⟨?_, ?_, ?_⟩ <;> grind

theorem Half.width {i : ι} {P Q : Part ι K} (h : Half i P Q) (o : ∀ j, P.A j ≤ P.B j) :
    (∀ j, Q.B j - Q.A j = if j = i then (P.B j - P.A j) / 2 else P.B j - P.A j) ∨ (∀ j, P.B j - P.A j = 0) ∧ (fun j => Q.B j - Q.A j) = (fun j => P.B j - P.A j) ∨
      (∀ j, Q.B j - Q.A j ≤ P.B j - P.A j) ∧ ∃ j, 0 < P.B j - P.A j ∧ Q.B j - Q.A j = 0 := by
  have hw := h.within o
  cases h with
  | whole h => exact .inr (.inl ⟨fun j => by rw [h j]; grind, rfl⟩)
  | @sides side j s l =>
    refine .inr (.inr ⟨fun j => by have := hw j; grind, j, by grind, ?_⟩)
    unfold atSides; dsimp only
    rcases Int.lt_trichotomy (side j) 0 with n | n | n
    · rw [ite_eq_left n, ite_eq_right (by omega)]; grind
    · exact absurd n s
    · rw [ite_eq_left n, ite_eq_right (by omega)]; grind
  | lower => left; intro j; dsimp only; unfold set; split
             · next e => subst e; unfold Part.mid middle; grind
             · rfl
  | upper => left; intro j; dsimp only; unfold set; split
             · next e => subst e; unfold Part.mid middle; grind
             · rfl

/-- Two values that F x may have, also by an answer whose bound is met exactly, are less than Eps apart. -/
def Even (f : Functions K) (F : Prog ι K) (Eps : K) (x : ι → K) : Prop := ∀ y y', F.Might f x y → F.Might f x y' → y' - y < Eps

/-- **The search for the least value ends.** In every place of the box F has a value, whichever of its answers comes, and two of these are less than Eps apart.
The tools become as exact as one likes, and again and again the widest interval is the one that is cut. -/
theorem least_ends {f : Functions K} (r : f.Right) (ar : Archimedean K) (ne : Nested K) {w : Nat → Part ι K → Best ι K → Tools K} {F : Prog ι K} {I : List ι}
    (hw : ∀ d P U, (w d P U).Right f) (ex : ∀ (P : Nat → Part ι K) (U : Nat → Best ι K), Exact (fun k => w k (P k) (U k)) f)
    (fair : ∀ n, ∃ d, n ≤ d ∧ ∀ (P : Part ι K) (E : Option (Ends ι K)) (i : ι), P.B i - P.A i ≤ P.B (which d P E) - P.A (which d P E))
    (hI : Whole I) (ho : F.Ordered) {A B : ι → K} (o : ∀ i, A i ≤ B i) (safe : ∀ x, Within A B x → F.Safe f x) (even : ∀ x, Within A B x → Even f F Eps x) :
    ∃ n H T, level (fun d P U => ends (w d P U) I P F) which Eps n 0 [⟨A, B⟩] none = some (some (H, T)) ∧
      (∀ x, Within A B x → ∀ y, F.Gives f x y → H - Eps ≤ y) ∧ Within A B T ∧ ∃ y, F.Gives f T y ∧ y ≤ H := by
  generalize ha : (fun d P U => ends (w d P U) I P F) = ask
  have honest : ∀ d, Honest f F (ask d) := by intro d P U E op h; rw [← ha] at h; exact ends_sound r (hw d P U) hI op F h
  have roots : ∀ x, Within A B x → F.Roots f x := fun x hx => safe_roots F (safe x hx)
  have done : ∃ n V, level ask which Eps n 0 [⟨A, B⟩] none = some V := by
    refine Classical.byContradiction fun no => ?_
    have all := levels_some (ask := ask) (which := which) (Eps := Eps) (P := ⟨A, B⟩) fun n => by
      cases q : level ask which Eps n 0 [⟨A, B⟩] none with
      | none => rfl
      | some V => exact absurd ⟨n, V, q⟩ no
    have first : ∀ d, (levels ask which Eps ⟨A, B⟩ (d + 1)).1 = (tried (ask d) (levels ask which Eps ⟨A, B⟩ d).1 (levels ask which Eps ⟨A, B⟩ d).2).2.flatMap
        fun (P, E) => halve (which d) Eps (tried (ask d) (levels ask which Eps ⟨A, B⟩ d).1 (levels ask which Eps ⟨A, B⟩ d).2).1 P E := fun d => rfl
    have start : (levels ask which Eps ⟨A, B⟩ 0).1 = [⟨A, B⟩] := rfl
    generalize levels ask which Eps ⟨A, B⟩ = S at all first start
    obtain ⟨q, hq⟩ := deep_path (T := fun d => (tried (ask d) (S d).1 (S d).2).2)
      (R := fun d a b => b.1 ∈ halve (which d) Eps (tried (ask d) (S d).1 (S d).2).1 a.1 a.2)
      (fun d e => (all d).1 (by rw [← tried_parts (ask d) (S d).1 (S d).2]; rw [e]; rfl))
      (fun d b hb => by
        have m : b.1 ∈ (S (d + 1)).1 := by rw [← tried_parts (ask (d + 1)) (S (d + 1)).1 (S (d + 1)).2]; exact List.mem_map_of_mem hb
        rw [first] at m
        obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 m
        exact ⟨a, ha, h⟩)
    have q0 : (q 0).1 = ⟨A, B⟩ := by
      have m : (q 0).1 ∈ (S 0).1 := by rw [← tried_parts (ask 0) (S 0).1 (S 0).2]; exact List.mem_map_of_mem (hq 0).1
      rw [start] at m; exact List.mem_singleton.1 m
    have half := fun d => halve_cases (hq d).2
    have ord : ∀ d i, (q d).1.A i ≤ (q d).1.B i := by
      intro d
      induction d with
      | zero => rw [q0]; exact o
      | succ d ih => exact fun i => ((half d).2.within ih i).2.1
    have short := widths_least ar hI (W := fun k i => (q k).1.B i - (q k).1.A i) (fun k i => by have := ord k i; grind) (c := fun k => which k (q k).1 (q k).2)
      (fun k => (half k).2.width (ord k)) (fun n => by obtain ⟨d, hd, q⟩ := fair n; exact ⟨d, hd, q _ _⟩)
    have place : ∀ i, ∃ x, ∀ k, (q k).1.A i ≤ x ∧ x ≤ (q k).1.B i := fun i =>
      ne (fun k => (q k).1.A i) (fun k => (q k).1.B i) (fun k => ((half k).2.within (ord k) i).1) (fun k => ((half k).2.within (ord k) i).2.2) fun k => ord k i
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice place
    have sh : Shrinks (fun k => (q k).1.A) (fun k => (q k).1.B) (fun k => (q k).1.mid) x := {
      a := fun i => tends_of_le (c := 1) (by grind) (short i) fun ε _ => .of fun k h => by have := hx i k; unfold Close at *; constructor <;> grind
      b := fun i => tends_of_le (c := 1) (by grind) (short i) fun ε _ => .of fun k h => by have := hx i k; unfold Close at *; constructor <;> grind
      on := fun k i => hx i k
      mid := fun k => mid_within (ord k) }
    have x0 : Within A B x := fun i => by have := hx i 0; rw [q0] at this; exact this
    have best := fun d => tried_best (ask d) (S d).1 (S d).2 (q d) (hq d).1
    obtain ⟨V, hV⟩ := Classical.axiomOfChoice fun d => (best d).1
    obtain ⟨b, t, hb, ht, h⟩ := ends_tends r (ex (fun k => (q k).1) V) (fun k => hw _ _ _) sh hI F ho (safe x x0)
    have gap := even x x0 b t hb ht
    obtain ⟨N, h⟩ := h ((Eps - (t - b)) / 2) (by grind)
    obtain ⟨E, h1, h2, h3⟩ := h N (Nat.le_refl _)
    have e : (q N).2 = some E := by rw [hV N, ← ha]; exact h1
    obtain ⟨H, T, h4, h5⟩ := (best N).2 E e
    exact (half N).1 ⟨H, T, E, h4, e, by grind⟩
  obtain ⟨n, V, h⟩ := done
  have s := level_sound hI honest roots n 0 _ none _ (by
    intro P hP i; rw [List.mem_singleton.1 hP]; exact ⟨Std.le_refl _, o i, Std.le_refl _⟩) trivial h
  cases V with
  | some c => exact ⟨n, c.1, c.2, h, least_on_right hI honest roots o h⟩
  | none =>
    -- F has a value in the box, so there is a best one
    have inA : Within A B A := fun i => ⟨Std.le_refl _, o i⟩
    have some_value : ∀ F : Prog ι K, F.Ordered → F.Safe f A → ∃ y, F.Gives f A y := by
      intro F
      induction F with
      | ret e => exact fun _ d => ⟨_, d, rfl⟩
      | test l u e p q ihp ihq =>
        intro ho d
        have := ho.1
        rcases (show e.value f A < u ∨ l < e.value f A by grind) with c | c
        · exact (ihp ho.2.1 (d.2.1 (Std.le_of_lt c))).imp fun y h => ⟨d.1, .inl ⟨c, h⟩⟩
        · exact (ihq ho.2.2 (d.2.2 (Std.le_of_lt c))).imp fun y h => ⟨d.1, .inr ⟨c, h⟩⟩
    obtain ⟨y, hy⟩ := some_value F ho (safe A inA)
    obtain ⟨H, T, e, _⟩ := s.2.2 _ (List.mem_singleton.mpr rfl) y ⟨A, y, inA, hy, Std.le_refl _⟩
    cases e

/-- For a function without tests it is enough that it has a value everywhere. -/
theorem least_formula_ends {f : Functions K} (r : f.Right) (ar : Archimedean K) (ne : Nested K) {w : Nat → Part ι K → Best ι K → Tools K} {t : Expr ι K} {I : List ι}
    (hw : ∀ d P U, (w d P U).Right f) (ex : ∀ (P : Nat → Part ι K) (U : Nat → Best ι K), Exact (fun k => w k (P k) (U k)) f)
    (fair : ∀ n, ∃ d, n ≤ d ∧ ∀ (P : Part ι K) (E : Option (Ends ι K)) (i : ι), P.B i - P.A i ≤ P.B (which d P E) - P.A (which d P E))
    (hI : Whole I) (e0 : 0 < Eps) {A B : ι → K} (o : ∀ i, A i ≤ B i) (d : ∀ x, Within A B x → t.Defined f x) :
    ∃ n H T, level (fun d P U => ends (w d P U) I P (.ret t)) which Eps n 0 [⟨A, B⟩] none = some (some (H, T)) ∧
      (∀ x, Within A B x → H - Eps ≤ t.value f x) ∧ Within A B T ∧ t.value f T ≤ H := by
  obtain ⟨n, H, T, h, l, hT, y, hy, u⟩ := least_ends (F := .ret t) r ar ne hw ex fair hI True.intro o d fun x _ y y' h h' => by
    have a : y = t.value f x := h
    have b : y' = t.value f x := h'
    rw [a, b, show t.value f x - t.value f x = 0 by grind]; exact e0
  exact ⟨n, H, T, h, fun x hx => l x hx _ ⟨d x hx, rfl⟩, hT, by rw [← hy.2]; exact u⟩
end
end
end Edoxa.Box
