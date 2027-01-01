/-
All zeros of a function of one number on an interval: `zeros_on` of edoxac/lib/creals.edoxa. Change both together.

- If the slope of F for any two places of a piece is above 0, F rises there (`goes_up`); so it has at most one zero (`one_zero`).
- If F is also below 0 at one end and above 0 at the other, it has a zero: the halves that keep the change of the sign shrink to it (`has_zero`). No theory of
  continuous functions is needed, for the slopes bound how fast F changes.
- What the search returns is right (`zeros_right`): each zero of F from A to B lies in one of the intervals of the list; each that is called `one` has exactly one zero; and they
  are in order and do not overlap.
Assumed as in Box.lean and BoxEnds.lean; F gives one number for each x, whichever answers its tests get (`Single`).
-/
import EdoxaProofs.BoxEnds
namespace Edoxa.Box
open Lean.Grind Edoxa.Ball

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
open Classical

/-- As `argument`, but m is any place of the piece too. So a slope holds for each two places. -/
noncomputable def anywhere (w : Tools K) (A B : K) : Unit → Slope Unit K :=
  fun _ => ⟨⟨(w.num A).lo, (w.num B).hi⟩, ⟨(w.num A).lo, (w.num B).hi⟩, some fun _ => ⟨1, 1⟩⟩

/-- The slope of e for each two places from A to B. -/
noncomputable def steep (w : Tools K) (A B : K) (e : Expr Unit K) : Option (Box K) := (walk w (anywhere w A B) e).bind fun z => z.s.map fun s => s ()

variable {f : Functions K} (r : f.Right) {w : Tools K} (hw : w.Right f)

/-- F from A to B changes by t for each step of one, with t in the slope. -/
def Changes (F : K → K) (A B : K) (s : Box K) : Prop := ∀ x y, A ≤ x → x ≤ B → A ≤ y → y ≤ B → ∃ t, s.Has t ∧ F x - F y = t * (x - y)

include r hw in
theorem steep_right {A B : K} {e : Expr Unit K} {s : Box K} (h : steep w A B e = some s) (ro : ∀ x, A ≤ x → x ≤ B → e.Roots f (at1 x)) :
    (∀ x, A ≤ x → x ≤ B → e.Defined f (at1 x)) ∧ Changes (fun x => e.value f (at1 x)) A B s := by
  simp only [steep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨z, h, t, hs, rfl⟩ := h
  have has : ∀ x, A ≤ x → x ≤ B → ∀ i, ((anywhere w A B) i).v.Has (at1 x i) := fun x a b i =>
    ⟨Std.le_trans (hw.num A).1 a, Std.le_trans b (hw.num B).2⟩
  have d : ∀ x, A ≤ x → x ≤ B → e.Defined f (at1 x) := fun x a b => (value_sound r hw (has x a b) e (ro x a b) h).1
  refine ⟨d, fun x y xa xb ya yb => ?_⟩
  have good : ∀ i, ((anywhere w A B) i).Good [()] (at1 x i) (at1 y i) fun _ => x - y := fun i =>
    ⟨has x xa xb i, has y ya yb i, has y ya yb i, fun s e => by
      cases e; exact ⟨fun _ => 1, fun _ => ⟨Std.le_refl _, Std.le_refl _⟩, by simp only [dot, at1]; grind⟩⟩
  obtain ⟨q, hq, e⟩ := (walk_sound r hw good e (d x xa xb) (d y ya yb) h).s t hs
  exact ⟨q (), hq (), by dsimp only; rw [e]; simp only [dot]; grind⟩

section
variable {F : K → K} {A B : K} {s : Box K} (ch : Changes F A B s)

include ch in
theorem goes_up (p : 0 < s.lo) {x y : K} (xa : A ≤ x) (xy : x < y) (yb : y ≤ B) : F x < F y := by
  obtain ⟨t, ht, e⟩ := ch y x (by grind) yb xa (by grind)
  have := OrderedRing.mul_pos (show 0 < t from Std.lt_of_lt_of_le p ht.1) (show 0 < y - x by grind)
  grind
include ch in
theorem goes_down (p : s.hi < 0) {x y : K} (xa : A ≤ x) (xy : x < y) (yb : y ≤ B) : F y < F x := by
  obtain ⟨t, ht, e⟩ := ch y x (by grind) yb xa (by grind)
  have := OrderedRing.mul_pos (show 0 < -t by have := ht.2; grind) (show 0 < y - x by grind)
  grind

include ch in
theorem one_zero (p : 0 < s.lo ∨ s.hi < 0) {x y : K} (xa : A ≤ x) (xb : x ≤ B) (ya : A ≤ y) (yb : y ≤ B) (hx : F x = 0) (hy : F y = 0) : x = y := by
  refine Classical.byContradiction fun n => ?_
  rcases (show x < y ∨ y < x by grind) with c | c <;> rcases p with p | p
  · have := goes_up ch p xa c yb; grind
  · have := goes_down ch p xa c yb; grind
  · have := goes_up ch p ya c xb; grind
  · have := goes_down ch p ya c xb; grind

/-- The half where the sign changes. -/
noncomputable def signHalf (F : K → K) (P : K × K) : K × K := if F ((P.1 + P.2) / 2) < 0 then ((P.1 + P.2) / 2, P.2) else (P.1, (P.1 + P.2) / 2)
noncomputable def signPath (F : K → K) (P : K × K) : Nat → K × K
  | 0 => P
  | n + 1 => signHalf F (signPath F P n)

include ch in
theorem has_zero (ar : Archimedean K) (ne : Nested K) (ab : A ≤ B) (a : F A < 0) (b : 0 < F B) : ∃ x, A < x ∧ x < B ∧ F x = 0 := by
  have inv : ∀ n, A ≤ (signPath F (A, B) n).1 ∧ (signPath F (A, B) n).1 ≤ (signPath F (A, B) n).2 ∧ (signPath F (A, B) n).2 ≤ B ∧
      F (signPath F (A, B) n).1 < 0 ∧ 0 ≤ F (signPath F (A, B) n).2 := by
    intro n
    induction n with
    | zero => exact ⟨Std.le_refl _, ab, Std.le_refl _, a, Std.le_of_lt b⟩
    | succ n ih =>
      rw [signPath, signHalf]
      generalize signPath F (A, B) n = P at ih
      split
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> grind
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> grind
  have step : ∀ n, signPath F (A, B) (n + 1) = (((signPath F (A, B) n).1 + (signPath F (A, B) n).2) / 2, (signPath F (A, B) n).2) ∨
      signPath F (A, B) (n + 1) = ((signPath F (A, B) n).1, ((signPath F (A, B) n).1 + (signPath F (A, B) n).2) / 2) := by
    intro n
    rw [signPath, signHalf]
    split
    · exact .inl rfl
    · exact .inr rfl
  generalize signPath F (A, B) = p at inv step
  obtain ⟨x, hx⟩ := ne (fun n => (p n).1) (fun n => (p n).2) (fun n => by have := (inv n).2.1; rcases step n with e | e <;> rw [e] <;> dsimp only <;> grind)
    (fun n => by have := (inv n).2.1; rcases step n with e | e <;> rw [e] <;> dsimp only <;> grind) (fun n => (inv n).2.1)
  have w0 : Tends (fun n => (p n).2 - (p n).1) 0 :=
    widths_small ar (I := [()]) ⟨by simp, fun _ => by simp⟩ (W := fun n _ => (p n).2 - (p n).1) (fun n _ => by have := (inv n).2.1; grind) (c := fun _ => ())
      (fun n _ => by rw [ite_eq_left rfl]; rcases step n with e | e <;> rw [e] <;> dsimp only <;> grind) (fun n => ⟨n, Nat.le_refl _, fun _ => Std.le_refl _⟩) ()
  have inside : A ≤ x ∧ x ≤ B := ⟨Std.le_trans (inv 0).1 (hx 0).1, Std.le_trans (hx 0).2 (inv 0).2.2.1⟩
  -- F changes by at most c for each step of one, so F x is as close to 0 as one likes
  have hs : s.lo ≤ s.hi := by obtain ⟨t, ht, _⟩ := ch A B (Std.le_refl _) ab ab (Std.le_refl _); exact Std.le_trans ht.1 ht.2
  obtain ⟨c, c0, hc⟩ : ∃ c, 0 < c ∧ ∀ t, s.Has t → -c ≤ t ∧ t ≤ c := by
    refine ⟨greatest (-s.lo) s.hi + 1, ?_, fun t ht => ?_⟩
    · have := (le_greatest (-s.lo) s.hi); grind
    · have := (le_greatest (-s.lo) s.hi); have := ht.1; have := ht.2; constructor <;> grind
  have close : ∀ ε, 0 < ε → -(c * ε) ≤ F x ∧ F x ≤ c * ε := by
    intro ε e0
    obtain ⟨N, hN⟩ := w0 ε e0
    have h := hN N (Nat.le_refl _)
    have i := inv N
    have j := hx N
    simp only [Close] at h
    obtain ⟨t, ht, e⟩ := ch x (p N).1 inside.1 inside.2 i.1 (by grind)
    obtain ⟨t', ht', e'⟩ := ch x (p N).2 inside.1 inside.2 (by grind) i.2.2.1
    have m := mul_small (Std.le_of_lt c0) (hc t ht) (show -ε ≤ x - (p N).1 ∧ x - (p N).1 ≤ ε by constructor <;> grind)
    have m' := mul_small (Std.le_of_lt c0) (hc t' ht') (show -ε ≤ x - (p N).2 ∧ x - (p N).2 ≤ ε by constructor <;> grind)
    rw [← e] at m; rw [← e'] at m'
    constructor <;> grind
  have z : F x = 0 := by
    refine Classical.byContradiction fun n => ?_
    have q : ∀ y : K, 0 < y → c * (y / 2 / c) = y / 2 := fun y _ => by
      rw [Field.div_eq_mul_inv (y / 2), CommSemiring.mul_comm, Semiring.mul_assoc, CommSemiring.mul_comm c⁻¹, Field.mul_inv_cancel (by grind)]; grind
    rcases (show 0 < F x ∨ 0 < -F x by grind) with k | k
    · have := close _ (above_zero ⟨show 0 < F x / 2 by grind, c0⟩); rw [q _ k] at this; grind
    · have := close _ (above_zero ⟨show 0 < -F x / 2 by grind, c0⟩); rw [q _ k] at this; grind
  refine ⟨x, ?_, ?_, z⟩
  · refine Classical.byContradiction fun n => ?_
    rw [show x = A by grind] at z; grind
  · refine Classical.byContradiction fun n => ?_
    rw [show x = B by grind] at z; grind
end

/-! ### The search -/

/-- The formula that F is for all numbers from A to B: each test gets an answer that is right for all of them. -/
noncomputable def formulaOn (w : Tools K) (A B : K) : Prog Unit K → Option (Expr Unit K)
  | .ret e => some e
  | .test l u e p q => match answers w [()] (at1 A) (at1 B) (at1 ((A + B) / 2)) l u e with
    | none => none
    | some s => if s.left = true then formulaOn w A B p else if s.right = true then formulaOn w A B q else none

/-- -1: F is below 0 for all numbers from A to B; 1: above 0; 0: not known. -/
noncomputable def sgn (w : Tools K) (A B : K) (F : Prog Unit K) : Int :=
  match (formulaOn w A B F).bind fun e => says w [()] (at1 A) (at1 B) (at1 ((A + B) / 2)) 0 0 e told with
  | none => 0
  | some s => if s.left = true then -1 else if s.right = true then 1 else 0

/-- 1: F rises from A to B; -1: it falls; 0: not known. -/
noncomputable def way (w : Tools K) (A B : K) (F : Prog Unit K) : Int :=
  match (formulaOn w A B F).bind (steep w A B) with
  | none => 0
  | some s => if 0 < s.lo then 1 else if s.hi < 0 then -1 else 0

/-- `zero_at X`, with the interval that was given to `inverse`; or `unclear lo hi`. -/
structure Item (K : Type) where
  lo : K
  hi : K
  one : Bool

noncomputable def unclear (A B : K) : List (Item K) → List (Item K)
  | [] => [⟨A, B, false⟩]
  | z :: zs => if z.one = false ∧ z.lo = B then ⟨A, z.hi, false⟩ :: zs else ⟨A, B, false⟩ :: z :: zs

/-- `found`. wa and wb go a little beyond the ends of the whole interval, where the sign in the end itself is not known; else they change nothing. -/
noncomputable def find (w : K → K → Nat → Tools K) (cut : K → K → Nat → K) (stop : K → K → Nat → Bool) (wa wb : K → K) (F : Prog Unit K) :
    Nat → K → K → List (Item K) → List (Item K)
  | n, A, B, rest =>
    if sgn (w A B n) A B F ≠ 0 then rest
    else if way (w (wa A) (wb B) n) (wa A) (wb B) F ≠ 0 ∧ sgn (w (wa A) (wa A) n) (wa A) (wa A) F ≠ 0 ∧ sgn (w (wb B) (wb B) n) (wb B) (wb B) F ≠ 0 then
      if sgn (w (wa A) (wa A) n) (wa A) (wa A) F = sgn (w (wb B) (wb B) n) (wb B) (wb B) F then rest else ⟨wa A, wb B, true⟩ :: rest
    else match n with
      | 0 => unclear A B rest
      | n + 1 => if stop A B n = true then unclear A B rest else
          find w cut stop wa wb F n A (cut A B n) (find w cut stop wa wb F n (cut A B n) B rest)

/-- F gives one number at most. -/
def Single (f : Functions K) (F : Prog Unit K) (x : K) : Prop := ∀ y y', F.Gives f (at1 x) y → F.Gives f (at1 x) y' → y = y'
def Zero (f : Functions K) (F : Prog Unit K) (x : K) : Prop := F.Gives f (at1 x) 0

include r hw in
theorem formulaOn_right {A B : K} (ab : A ≤ B) {F : Prog Unit K} {e : Expr Unit K} : formulaOn w A B F = some e → (∀ x, A ≤ x → x ≤ B → F.Roots f (at1 x)) →
    ∀ x, A ≤ x → x ≤ B → e.Roots f (at1 x) ∧ (e.Defined f (at1 x) → F.Gives f (at1 x) (e.value f (at1 x))) := by
  induction F with
  | ret e' => intro h ro x a b; cases h; exact ⟨ro x a b, fun d => ⟨d, rfl⟩⟩
  | test l u t p q ihp ihq =>
    intro h ro
    simp only [formulaOn] at h
    split at h
    · cases h
    next s hs =>
    have snd := fun x (a : A ≤ x) (b : x ≤ B) => answers_sound r hw whole1 (within1 (x := (A + B) / 2) (by constructor <;> grind)) hs (within1 ⟨a, b⟩) (ro x a b).1
    split at h
    next c =>
      intro x a b
      have t := snd x a b
      have i := ihp h (fun x a b => (ro x a b).2.1 ((snd x a b).2.left c)) x a b
      exact ⟨i.1, fun d => ⟨t.1, .inl ⟨t.2.left c, i.2 d⟩⟩⟩
    split at h
    next c =>
      intro x a b
      have t := snd x a b
      have i := ihq h (fun x a b => (ro x a b).2.2 ((snd x a b).2.right c)) x a b
      exact ⟨i.1, fun d => ⟨t.1, .inr ⟨t.2.right c, i.2 d⟩⟩⟩
    · cases h

include r hw in
theorem sgn_right {A B : K} (ab : A ≤ B) {F : Prog Unit K} (ro : ∀ x, A ≤ x → x ≤ B → F.Roots f (at1 x)) :
    (sgn w A B F = -1 → ∀ x, A ≤ x → x ≤ B → ∃ y, F.Gives f (at1 x) y ∧ y < 0) ∧ (sgn w A B F = 1 → ∀ x, A ≤ x → x ≤ B → ∃ y, F.Gives f (at1 x) y ∧ 0 < y) ∧
      (sgn w A B F = -1 ∨ sgn w A B F = 0 ∨ sgn w A B F = 1) := by
  unfold sgn
  split
  · simp
  next s h =>
  obtain ⟨e, he, hs⟩ := Option.bind_eq_some_iff.1 h
  have snd := fun x (a : A ≤ x) (b : x ≤ B) => says_sound r hw whole1 (within1 (x := (A + B) / 2) (by constructor <;> grind)) hs (within1 ⟨a, b⟩) (formulaOn_right r hw ab he ro x a b).1
  refine ⟨fun c x a b => ?_, fun c x a b => ?_, ?_⟩
  · have i := (formulaOn_right r hw ab he ro x a b).2 (snd x a b).1
    refine ⟨_, i, (snd x a b).2.left ?_⟩
    refine Classical.byContradiction fun n => ?_
    rw [ite_eq_right n] at c
    split at c <;> simp at c
  · have i := (formulaOn_right r hw ab he ro x a b).2 (snd x a b).1
    refine ⟨_, i, (snd x a b).2.right ?_⟩
    refine Classical.byContradiction fun n => ?_
    rw [ite_eq_right n] at c
    split at c <;> simp at c
  · split
    · simp
    split <;> simp

include r hw in
/-- What is known of a piece where F rises, or falls, and where its sign at both ends is known. -/
theorem piece_right (ar : Archimedean K) (ne : Nested K) {w1 w2 : Tools K} (hw1 : w1.Right f) (hw2 : w2.Right f) {A B : K} (ab : A ≤ B) {F : Prog Unit K}
    (ro : ∀ x, A ≤ x → x ≤ B → F.Roots f (at1 x)) (si : ∀ x, A ≤ x → x ≤ B → Single f F x) (h : way w A B F ≠ 0) (a0 : sgn w1 A A F ≠ 0) (b0 : sgn w2 B B F ≠ 0) :
    if sgn w1 A A F = sgn w2 B B F then ∀ x, A ≤ x → x ≤ B → ¬ Zero f F x
    else ∃ x, A < x ∧ x < B ∧ Zero f F x ∧ ∀ y, A ≤ y → y ≤ B → Zero f F y → y = x := by
  unfold way at h
  split at h
  · exact absurd rfl h
  next s hs =>
  obtain ⟨e, he, st⟩ := Option.bind_eq_some_iff.1 hs
  have g := formulaOn_right r hw ab he ro
  obtain ⟨d, ch⟩ := steep_right r hw st fun x a b => (g x a b).1
  have p : 0 < s.lo ∨ s.hi < 0 := by
    refine Classical.byContradiction fun n => h ?_
    rw [ite_eq_right fun c => n (.inl c), ite_eq_right fun c => n (.inr c)]
  have val : ∀ x, A ≤ x → x ≤ B → ∀ y, F.Gives f (at1 x) y → y = e.value f (at1 x) := fun x a b y hy => si x a b _ _ hy ((g x a b).2 (d x a b))
  have zero : ∀ x, A ≤ x → x ≤ B → (Zero f F x ↔ e.value f (at1 x) = 0) := fun x a b =>
    ⟨fun z => (val x a b _ z).symm, fun z => by have := (g x a b).2 (d x a b); rw [z] at this; exact this⟩
  have rA := sgn_right r hw1 (Std.le_refl A) (F := F) fun x a b => ro x a (Std.le_trans b ab)
  have rB := sgn_right r hw2 (Std.le_refl B) (F := F) fun x a b => ro x (Std.le_trans ab a) b
  have nA : sgn w1 A A F = -1 → e.value f (at1 A) < 0 := fun c => by
    obtain ⟨y, h, l⟩ := rA.1 c A (Std.le_refl _) (Std.le_refl _); rwa [← val A (Std.le_refl _) ab y h]
  have pA : sgn w1 A A F = 1 → 0 < e.value f (at1 A) := fun c => by
    obtain ⟨y, h, l⟩ := rA.2.1 c A (Std.le_refl _) (Std.le_refl _); rwa [← val A (Std.le_refl _) ab y h]
  have nB : sgn w2 B B F = -1 → e.value f (at1 B) < 0 := fun c => by
    obtain ⟨y, h, l⟩ := rB.1 c B (Std.le_refl _) (Std.le_refl _); rwa [← val B ab (Std.le_refl _) y h]
  have pB : sgn w2 B B F = 1 → 0 < e.value f (at1 B) := fun c => by
    obtain ⟨y, h, l⟩ := rB.2.1 c B (Std.le_refl _) (Std.le_refl _); rwa [← val B ab (Std.le_refl _) y h]
  have tA := rA.2.2
  have tB := rB.2.2
  generalize sgn w1 A A F = a at *
  generalize sgn w2 B B F = b at *
  have up := fun (c : 0 < s.lo) x (xa : A ≤ x) (xb : x ≤ B) => And.intro
    (show A < x → e.value f (at1 A) < e.value f (at1 x) from fun l => goes_up ch c (Std.le_refl _) l xb) (show x < B → e.value f (at1 x) < e.value f (at1 B) from fun l => goes_up ch c xa l (Std.le_refl _))
  have dn := fun (c : s.hi < 0) x (xa : A ≤ x) (xb : x ≤ B) => And.intro
    (show A < x → e.value f (at1 x) < e.value f (at1 A) from fun l => goes_down ch c (Std.le_refl _) l xb) (show x < B → e.value f (at1 B) < e.value f (at1 x) from fun l => goes_down ch c xa l (Std.le_refl _))
  split
  next q =>
    subst q
    intro x xa xb z
    have z := (zero x xa xb).1 z
    have hA : x = A → e.value f (at1 x) = e.value f (at1 A) := fun e => by rw [e]
    have hB : x = B → e.value f (at1 x) = e.value f (at1 B) := fun e => by rw [e]
    rcases tA with t | t | t
    · have := nA t; have := nB t
      rcases p with p | p
      · have := (up p x xa xb).2; grind
      · have := (dn p x xa xb).1; grind
    · exact a0 t
    · have := pA t; have := pB t
      rcases p with p | p
      · have := (up p x xa xb).1; grind
      · have := (dn p x xa xb).2; grind
  next q =>
    have some : ∃ x, A < x ∧ x < B ∧ e.value f (at1 x) = 0 := by
      rcases tA with t | t | t
      · exact has_zero ch ar ne ab (nA t) (pB (by omega))
      · exact absurd t a0
      · have ch' : Changes (fun x => -e.value f (at1 x)) A B (neg s) := fun x y a b c d => by
          obtain ⟨t, ht, e⟩ := ch x y a b c d
          exact ⟨-t, neg_sound ht, by grind⟩
        obtain ⟨x, a, b, z⟩ := has_zero ch' ar ne ab (by have := pA t; grind) (by have := nB (by omega); grind)
        exact ⟨x, a, b, by grind⟩
    obtain ⟨x, a, b, z⟩ := some
    have a := Std.le_of_lt a
    exact ⟨x, by assumption, b, (zero x a (Std.le_of_lt b)).2 z, fun y ya yb hy => one_zero ch p ya yb a (Std.le_of_lt b) ((zero y ya yb).1 hy) z⟩

/-- What the list says is right; lo is where it begins. -/
structure Listed (f : Functions K) (F : Prog Unit K) (lo hi : K) (Zs : List (Item K)) : Prop where
  one : ∀ z ∈ Zs, z.one = true → ∃ x, z.lo < x ∧ x < z.hi ∧ Zero f F x ∧ ∀ y, z.lo ≤ y → y ≤ z.hi → Zero f F y → y = x
  within : ∀ z ∈ Zs, lo ≤ z.lo ∧ z.lo ≤ z.hi ∧ z.hi ≤ hi
  order : Zs.Pairwise fun a b => a.hi ≤ b.lo

theorem Listed.nil {F : Prog Unit K} {lo hi : K} : Listed f F lo hi [] := ⟨by simp, by simp, List.Pairwise.nil⟩

theorem Listed.cons {F : Prog Unit K} {lo P Q hi : K} {Zs : List (Item K)} (h : Listed f F Q hi Zs) (a : lo ≤ P) (b : P ≤ Q) (c : Q ≤ hi) {o : Bool}
    (one : o = true → ∃ x, P < x ∧ x < Q ∧ Zero f F x ∧ ∀ y, P ≤ y → y ≤ Q → Zero f F y → y = x) : Listed f F lo hi (⟨P, Q, o⟩ :: Zs) where
  one := fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact one
    · exact h.one z hz
  within := fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a, b, c⟩
    · have := h.within z hz; exact ⟨by grind, this.2⟩
  order := List.pairwise_cons.2 ⟨fun z hz => (h.within z hz).1, h.order⟩

theorem Listed.more {F : Prog Unit K} {lo lo' hi : K} {Zs : List (Item K)} (h : Listed f F lo hi Zs) (a : lo' ≤ lo) : Listed f F lo' hi Zs :=
  ⟨h.one, fun z hz => ⟨Std.le_trans a (h.within z hz).1, (h.within z hz).2⟩, h.order⟩

/-- x lies in one of the intervals. -/
def Covers (Zs : List (Item K)) (x : K) : Prop := ∃ z ∈ Zs, z.lo ≤ x ∧ x ≤ z.hi

theorem unclear_right {F : Prog Unit K} {A B lo hi : K} {Zs : List (Item K)} (h : Listed f F B hi Zs) (a : lo ≤ A) (ab : A ≤ B) (b : B ≤ hi) :
    Listed f F lo hi (unclear A B Zs) ∧ (∀ x, A ≤ x → x ≤ B → Covers (unclear A B Zs) x) ∧ ∀ x, Covers Zs x → Covers (unclear A B Zs) x := by
  cases Zs with
  | nil => exact ⟨h.cons a ab b (fun c => by cases c), fun x p q => ⟨_, List.mem_cons_self, p, q⟩, fun x ⟨z, hz, _⟩ => by cases hz⟩
  | cons z zs =>
    have hz := h.within z List.mem_cons_self
    have tail : Listed f F z.hi hi zs := ⟨fun y hy => h.one y (List.mem_cons_of_mem _ hy), fun y hy => ⟨(List.pairwise_cons.1 h.order).1 y hy, (h.within y (List.mem_cons_of_mem _ hy)).2⟩,
      (List.pairwise_cons.1 h.order).2⟩
    unfold unclear
    dsimp only
    split
    next c =>
      refine ⟨tail.cons a (by grind) hz.2.2 (fun c => by cases c), fun x p q => ⟨_, List.mem_cons_self, p, by dsimp only; grind⟩, fun x ⟨y, hy, p, q⟩ => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, by dsimp only; grind, q⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, p, q⟩
    · exact ⟨h.cons a ab b (fun c => by cases c), fun x p q => ⟨_, List.mem_cons_self, p, q⟩, fun x ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩⟩

include r in
/-- **`zeros_on` is right.** T is how far it may look beyond A0 and B0. Each zero of F from A0 to B0 lies in an interval of the list; each that is called `one` has exactly one
zero; they are in order, do not overlap, and lie in [A0 - T, B0 + T]. And so do the zeros that are named, as `inverse` finds the only one there is. -/
theorem zeros_right (ar : Archimedean K) (ne : Nested K) {w : K → K → Nat → Tools K} (hw : ∀ A B n, (w A B n).Right f) {cut : K → K → Nat → K} {stop : K → K → Nat → Bool}
    {wa wb : K → K} {F : Prog Unit K} {A0 B0 T : K} (t0 : 0 ≤ T) (ab0 : A0 ≤ B0)
    (inner : ∀ A B n, A ≤ B → stop A B n = false → A < cut A B n ∧ cut A B n < B)
    (ha : ∀ x, x ≠ A0 → wa x = x) (ha0 : A0 - T ≤ wa A0 ∧ wa A0 ≤ A0) (hb : ∀ x, x ≠ B0 → wb x = x) (hb0 : B0 ≤ wb B0 ∧ wb B0 ≤ B0 + T)
    (ro : ∀ x, A0 - T ≤ x → x ≤ B0 + T → F.Roots f (at1 x)) (si : ∀ x, A0 - T ≤ x → x ≤ B0 + T → Single f F x) (n : Nat) :
    Listed f F (A0 - T) (B0 + T) (find w cut stop wa wb F n A0 B0 []) ∧ ∀ x, A0 ≤ x → x ≤ B0 → Zero f F x → Covers (find w cut stop wa wb F n A0 B0 []) x := by
  have main : ∀ n A B rest, A0 ≤ A → A ≤ B → B ≤ B0 → (B = B0 ∨ A0 < B) → Listed f F (wb B) (B0 + T) rest →
      Listed f F (wa A) (B0 + T) (find w cut stop wa wb F n A B rest) ∧ (∀ x, A ≤ x → x ≤ B → Zero f F x → Covers (find w cut stop wa wb F n A B rest) x) ∧
        ∀ x, Covers rest x → Covers (find w cut stop wa wb F n A B rest) x := by
    intro n
    have lw : ∀ A, A0 ≤ A → A0 - T ≤ wa A ∧ wa A ≤ A := fun A h => by
      by_cases e : A = A0
      · rw [e]; exact ha0
      · rw [ha A e]; constructor <;> grind
    have uw : ∀ B, B ≤ B0 → B ≤ wb B ∧ wb B ≤ B0 + T := fun B h => by
      by_cases e : B = B0
      · rw [e]; exact hb0
      · rw [hb B e]; constructor <;> grind
    have bad : ∀ {A B rest}, A0 ≤ A → A ≤ B → B ≤ B0 → Listed f F (wb B) (B0 + T) rest →
        Listed f F (wa A) (B0 + T) (unclear A B rest) ∧ (∀ x, A ≤ x → x ≤ B → Zero f F x → Covers (unclear A B rest) x) ∧ ∀ x, Covers rest x → Covers (unclear A B rest) x := by
      intro A B rest a ab b h
      have := unclear_right (h.more (uw B b).1) (lw A a).2 ab (Std.le_trans (uw B b).1 (uw B b).2)
      exact ⟨this.1, fun x p q _ => this.2.1 x p q, this.2.2⟩
    induction n with
    | zero =>
      intro A B rest a ab b bb h
      have la := lw A a
      have lb := uw B b
      have wide : wa A ≤ wb B := Std.le_trans la.2 (Std.le_trans ab lb.1)
      have sm := h.more wide
      unfold find
      split
      next s =>
        have q := sgn_right r (hw A B 0) ab (F := F) fun x p q => ro x (by grind) (by grind)
        refine ⟨sm, fun x p p' z => ?_, fun _ h => h⟩
        rcases q.2.2 with c | c | c
        · obtain ⟨y, hy, l⟩ := q.1 c x p p'; have := si x (by grind) (by grind) _ _ hy z; grind
        · exact absurd c s
        · obtain ⟨y, hy, l⟩ := q.2.1 c x p p'; have := si x (by grind) (by grind) _ _ hy z; grind
      split
      next s =>
        have q := piece_right r (hw (wa A) (wb B) 0) ar ne (hw (wa A) (wa A) 0) (hw (wb B) (wb B) 0) wide (fun x p q => ro x (by grind) (by grind)) (fun x p q => si x (by grind) (by grind)) s.1 s.2.1 s.2.2
        split
        next c =>
          rw [ite_eq_left c] at q
          exact ⟨sm, fun x p p' z => absurd z (q x (by grind) (by grind)), fun _ h => h⟩
        next c =>
          rw [ite_eq_right c] at q
          exact ⟨h.cons (Std.le_refl _) wide lb.2 fun _ => q, fun x p p' z => ⟨_, List.mem_cons_self, by dsimp only; grind, by dsimp only; grind⟩, fun x ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩⟩
      · exact bad a ab b h
    | succ n ih =>
      intro A B rest a ab b bb h
      have la := lw A a
      have lb := uw B b
      have wide : wa A ≤ wb B := Std.le_trans la.2 (Std.le_trans ab lb.1)
      have sm := h.more wide
      unfold find
      split
      next s =>
        have q := sgn_right r (hw A B (n + 1)) ab (F := F) fun x p q => ro x (by grind) (by grind)
        refine ⟨sm, fun x p p' z => ?_, fun _ h => h⟩
        rcases q.2.2 with c | c | c
        · obtain ⟨y, hy, l⟩ := q.1 c x p p'; have := si x (by grind) (by grind) _ _ hy z; grind
        · exact absurd c s
        · obtain ⟨y, hy, l⟩ := q.2.1 c x p p'; have := si x (by grind) (by grind) _ _ hy z; grind
      split
      next s =>
        have q := piece_right r (hw (wa A) (wb B) (n + 1)) ar ne (hw (wa A) (wa A) (n + 1)) (hw (wb B) (wb B) (n + 1)) wide (fun x p q => ro x (by grind) (by grind)) (fun x p q => si x (by grind) (by grind)) s.1 s.2.1 s.2.2
        split
        next c =>
          rw [ite_eq_left c] at q
          exact ⟨sm, fun x p p' z => absurd z (q x (by grind) (by grind)), fun _ h => h⟩
        next c =>
          rw [ite_eq_right c] at q
          exact ⟨h.cons (Std.le_refl _) wide lb.2 fun _ => q, fun x p p' z => ⟨_, List.mem_cons_self, by dsimp only; grind, by dsimp only; grind⟩, fun x ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩⟩
      dsimp only
      split
      · exact bad a ab b h
      next c =>
      obtain ⟨m1, m2⟩ := inner A B n ab (by simpa using c)
      generalize cut A B n = M at *
      have i := ih M B rest (by grind) (by grind) b bb h
      have eM : wa M = wb M := by rw [ha M (by grind), hb M (by grind)]
      have j := ih A M _ a (by grind) (by grind) (.inr (by grind)) (by rw [← eM]; exact i.1)
      refine ⟨j.1, fun x p q z => ?_, fun x h => j.2.2 x (i.2.2 x h)⟩
      rcases Std.le_total (a := x) (b := M) with l | l
      · exact j.2.1 x p l z
      · exact j.2.2 x (i.2.1 x l q z)
  have m := main n A0 B0 [] (Std.le_refl _) ab0 (Std.le_refl _) (.inl rfl) Listed.nil
  exact ⟨m.1.more ha0.1, m.2.1⟩

end
end Edoxa.Box
