/-
Completeness of the amended LRT (Lrt.lean): a program that converges strongly has an answer for every ε.

Definition 6.5 of Marcial-Romero and Escardo (2007): a program of type real converges strongly if every strategy, that is every way of
choosing among the right answers of its tests, brings it to intervals as narrow as one likes. Here

* `Known D p ρ t J`   after finitely many steps it is known that t is in J. This is the run of LRT: it asks for nothing, there is no ε, and
                      all is run that can be run. D says which tests are decided, and how
* `Honest σ`          σ is what a strategy can choose: where any answer of a test is ever seen to be right, that of σ is
* `Converges t`       for every honest σ, and every ε, an interval no wider than ε gets known

and shown is

* `ask_iff`           the answers within ε are exactly what gets known and is no wider than ε: asking loses nothing and invents nothing
* `complete`          **completeness**: t converges strongly if and only if for every honest σ, and every ε, there is an answer
* `played_honest`     there are honest choices, for each preference: deciding the tests one by one never leads into a dead end
* `answers`           so a program that converges has one set of choices with an answer for every ε: a choice, once made, need never be
                      taken back when more is asked for; `one_real`: and exactly one number is in all these answers
* `test_ends`         a test whose number is known more narrowly than r - l has its answer, whichever interval was found
* `conv_cons`, `conv_tail`, `conv_op`   what is made of convergent parts converges; for an operation that is continuous, as + and * are
                      (`add_continuous`, `mul_continuous`)
* `silent`            Ω has no answer at all; `cut_off`: but tail [0, 1] (cons [-1, -1/2] Ω) is -1, as in LRT. If `tail` asked for a
                      fixed number of bits, as it did at first, this program would have no answer (`fixed_bits_fail`)

An answer exists: that is not to say that any order of asking finds it. If a part does not converge, one that asks it for more than it can
give waits for ever. That `Known` is what the small steps of LRT reach is shown in LrtOld.lean, for programs without the new constructs.
-/
import EdoxaProofs.Lrt
namespace Edoxa.Lrt
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false

/-- Which tests are decided, and how. -/
abbrev Decided (K : Type) := Addr → Env K → Term K → Bool → Prop

/-! ### The run -/

variable (L : Prop) (D : Decided K)

mutual
inductive Goes : Addr → Env K → Term K → Addr → Env K → Term K → Prop where
  | var {p ρ i p' ρ' t} : ρ.get p i p' ρ' t → Goes p ρ (.var i) p' ρ' t
  | app {p ρ t u b ρ'} : Shows (0 :: p) ρ t (.fn b ρ') → Goes p ρ (.app t u) (1 :: p) (.name u ρ ρ') b
  | fix {p ρ t b ρ'} : Shows (0 :: p) ρ t (.fn b ρ') → Goes p ρ (.fix t) (1 :: p) (.name (.fix t) ρ ρ') b
  | iteTrue {p ρ c t u} : Shows (0 :: p) ρ c (.bool true) → Goes p ρ (.ite c t u) (1 :: p) ρ t
  | iteFalse {p ρ c t u} : Shows (0 :: p) ρ c (.bool false) → Goes p ρ (.ite c t u) (2 :: p) ρ u
  | share {p ρ t u} : Goes p ρ (.share t u) (1 :: p) (.one t ρ (0 :: p) ρ) u
inductive Shows : Addr → Env K → Term K → Value K → Prop where
  | head {p ρ t p' ρ' t' w} : Goes p ρ t p' ρ' t' → Shows p' ρ' t' w → Shows p ρ t w
  | lam {p ρ t} : Shows p ρ (.lam t) (.fn t ρ)
  | nat {p ρ n} : Shows p ρ (.nat n) (.nat n)
  | bool {p ρ b} : Shows p ρ (.bool b) (.bool b)
  | succ {p ρ t n} : Shows (0 :: p) ρ t (.nat n) → Shows p ρ (.succ t) (.nat (n + 1))
  | pred {p ρ t n} : Shows (0 :: p) ρ t (.nat n) → Shows p ρ (.pred t) (.nat (n - 1))
  | isZero {p ρ t n} : Shows (0 :: p) ρ t (.nat n) → Shows p ρ (.isZero t) (.bool (n == 0))
  | left {p ρ l r t J} : Known (0 :: p) ρ t J → J.hi < r → D p ρ (.rtest l r t) true → Shows p ρ (.rtest l r t) (.bool true)
  | right {p ρ l r t J} : Known (0 :: p) ρ t J → l < J.lo → D p ρ (.rtest l r t) false → Shows p ρ (.rtest l r t) (.bool false)
inductive Known : Addr → Env K → Term K → Ival K → Prop where
  | head {p ρ t p' ρ' t' J} : Goes p ρ t p' ρ' t' → Known p' ρ' t' J → Known p ρ t J
  | rat {p ρ q} : Known p ρ (.rat q) ⟨q, q⟩
  | known {p ρ a b t} : a ≤ b → Known p ρ (.cons a b t) ⟨a, b⟩
  | cons {p ρ a b t J} : a ≤ b → Known (0 :: p) ρ t J → Known p ρ (.cons a b t) (J.map (consOf a b))
  | tail {p ρ a b t J} : a < b → Known (0 :: p) ρ t J → Known p ρ (.tail a b t) (J.map (tailOf a b))
  | op {p ρ f t u I J M} : Known (0 :: p) ρ t I → Known (1 :: p) ρ u J → (∀ x y, I.Has x → J.Has y → M.Has (f x y)) →
      Known p ρ (.op f t u) M
  | limit {p ρ t n J} : L → Known (n :: p) ρ (.app t (.nat n)) J → Known p ρ (.limit t) ⟨J.lo - half n, J.hi + half n⟩
end

/-- An answer that is seen to be right. -/
def Seen (p : Addr) (ρ : Env K) : Term K → Bool → Prop
  | .rtest _ r t, true => ∃ J, Known L D (0 :: p) ρ t J ∧ J.hi < r
  | .rtest l _ t, false => ∃ J, Known L D (0 :: p) ρ t J ∧ l < J.lo
  | _, _ => False

/-- All tests are decided, as σ says. -/
def byChoice (σ : Choice K) : Decided K := fun p ρ t b => σ p ρ t = b

/-- σ can be the choices of a strategy: it never insists on an answer that is not seen to be right while the other one is. -/
def Honest (σ : Choice K) : Prop := ∀ p ρ t b, Seen L (byChoice σ) p ρ t b → Seen L (byChoice σ) p ρ t (σ p ρ t)

/-- For the choices σ, intervals as narrow as one likes get known. -/
def Narrows (σ : Choice K) (p : Addr) (ρ : Env K) (t : Term K) : Prop :=
  ∀ ε, 0 < ε → ∃ J, Known L (byChoice σ) p ρ t J ∧ J.hi - J.lo ≤ ε

/-- **Strong convergence** (definition 6.5 of the paper on LRT). -/
def Converges (t : Term K) : Prop := ∀ σ, Honest L σ → Narrows L σ [] .nil t

variable {L D}

/-! ### Asking and running -/

mutual
theorem goes_head {σ : Choice K} {p ρ t p' ρ' t'} : Goes L (byChoice σ) p ρ t p' ρ' t' → Head L σ p ρ t p' ρ' t'
  | .var h => .var h
  | .app h => .app (shows_eval h)
  | .fix h => .fix (shows_eval h)
  | .iteTrue h => .iteTrue (shows_eval h)
  | .iteFalse h => .iteFalse (shows_eval h)
  | .share => .share
theorem shows_eval {σ : Choice K} {p ρ t w} : Shows L (byChoice σ) p ρ t w → Eval L σ p ρ t w
  | .head h a => .head (goes_head h) (shows_eval a)
  | .lam => .lam
  | .nat => .nat
  | .bool => .bool
  | .succ a => .succ (shows_eval a)
  | .pred a => .pred (shows_eval a)
  | .isZero a => .isZero (shows_eval a)
  | .left a h s => .left (known_ask a) h s
  | .right a h s => .right (known_ask a) h s
/-- What gets known can be asked for: within its own width. -/
theorem known_ask {σ : Choice K} {p ρ t} {J : Ival K} : Known L (byChoice σ) p ρ t J → Ask L σ (J.hi - J.lo) p ρ t J
  | .head h a => .head (goes_head h) (known_ask a)
  | .rat => .rat (by grind)
  | .known h => .known h (by grind)
  | .cons h a => .cons h (known_ask a) (by simp only [Ival.map]; grind)
  | .tail h a => .tail h (known_ask a) (by simp only [Ival.map]; grind)
  | .op a b hf => .op (known_ask a) (known_ask b) hf (by grind)
  | .limit l a => .limit l (known_ask a) (by grind)
end

mutual
theorem head_goes {σ : Choice K} {p ρ t p' ρ' t'} : Head L σ p ρ t p' ρ' t' → Goes L (byChoice σ) p ρ t p' ρ' t'
  | .var h => .var h
  | .app h => .app (eval_shows h)
  | .fix h => .fix (eval_shows h)
  | .iteTrue h => .iteTrue (eval_shows h)
  | .iteFalse h => .iteFalse (eval_shows h)
  | .share => .share
theorem eval_shows {σ : Choice K} {p ρ t w} : Eval L σ p ρ t w → Shows L (byChoice σ) p ρ t w
  | .head h a => .head (head_goes h) (eval_shows a)
  | .lam => .lam
  | .nat => .nat
  | .bool => .bool
  | .succ a => .succ (eval_shows a)
  | .pred a => .pred (eval_shows a)
  | .isZero a => .isZero (eval_shows a)
  | .left a h s => .left (ask_known a) h s
  | .right a h s => .right (ask_known a) h s
theorem ask_known {σ : Choice K} {ε p ρ t} {J : Ival K} : Ask L σ ε p ρ t J → Known L (byChoice σ) p ρ t J
  | .head h a => .head (head_goes h) (ask_known a)
  | .kept a _ => ask_known a
  | .rat _ => .rat
  | .known h _ => .known h
  | .cons h a _ => .cons h (ask_known a)
  | .tail h a _ => .tail h (ask_known a)
  | .op a b hf _ => .op (ask_known a) (ask_known b) hf
  | .limit l a _ => .limit l (ask_known a)
end

/-- The answers within ε are what gets known and is narrow enough. -/
theorem ask_iff {σ : Choice K} {ε p ρ t} {J : Ival K} :
    Ask L σ ε p ρ t J ↔ Known L (byChoice σ) p ρ t J ∧ J.hi - J.lo ≤ ε :=
  ⟨fun a => ⟨ask_known a, (ask_width a).2⟩, fun ⟨a, h⟩ => .kept (known_ask a) h⟩

theorem narrows_iff {σ : Choice K} {p ρ} {t : Term K} : Narrows L σ p ρ t ↔ ∀ ε, 0 < ε → ∃ J, Ask L σ ε p ρ t J := by
  simp only [ask_iff]; exact Iff.rfl

/-- **Completeness.** A program converges strongly if and only if it has an answer for every ε, whatever a strategy chooses. -/
theorem complete {t : Term K} : Converges L t ↔ ∀ σ, Honest L σ → ∀ ε, 0 < ε → ∃ J, Ask L σ ε [] .nil t J :=
  ⟨fun h σ s => narrows_iff.1 (h σ s), fun h σ s => narrows_iff.2 (h σ s)⟩

/-! ### There are honest choices -/

mutual
/-- What is known stays known when more tests are decided. -/
theorem goes_mono {D E : Decided K} (h : ∀ p ρ t b, D p ρ t b → E p ρ t b) {p ρ t p' ρ' t'} :
    Goes L D p ρ t p' ρ' t' → Goes L E p ρ t p' ρ' t'
  | .var a => .var a
  | .app a => .app (shows_mono h a)
  | .fix a => .fix (shows_mono h a)
  | .iteTrue a => .iteTrue (shows_mono h a)
  | .iteFalse a => .iteFalse (shows_mono h a)
  | .share => .share
theorem shows_mono {D E : Decided K} (h : ∀ p ρ t b, D p ρ t b → E p ρ t b) {p ρ t w} : Shows L D p ρ t w → Shows L E p ρ t w
  | .head s a => .head (goes_mono h s) (shows_mono h a)
  | .lam => .lam
  | .nat => .nat
  | .bool => .bool
  | .succ a => .succ (shows_mono h a)
  | .pred a => .pred (shows_mono h a)
  | .isZero a => .isZero (shows_mono h a)
  | .left a o s => .left (known_mono h a) o (h _ _ _ _ s)
  | .right a o s => .right (known_mono h a) o (h _ _ _ _ s)
theorem known_mono {D E : Decided K} (h : ∀ p ρ t b, D p ρ t b → E p ρ t b) {p ρ t} {J : Ival K} : Known L D p ρ t J → Known L E p ρ t J
  | .head s a => .head (goes_mono h s) (known_mono h a)
  | .rat => .rat
  | .known o => .known o
  | .cons o a => .cons o (known_mono h a)
  | .tail o a => .tail o (known_mono h a)
  | .op a b hf => .op (known_mono h a) (known_mono h b) hf
  | .limit l a => .limit l (known_mono h a)
end

theorem seen_mono {D E : Decided K} (h : ∀ p ρ t b, D p ρ t b → E p ρ t b) {p ρ t b} (s : Seen L D p ρ t b) : Seen L E p ρ t b := by
  unfold Seen at *
  split at s
  · obtain ⟨J, a, o⟩ := s; exact ⟨J, known_mono h a, o⟩
  · obtain ⟨J, a, o⟩ := s; exact ⟨J, known_mono h a, o⟩
  · exact s

variable (L) in
/-- The run of a strategy, stage by stage. A test is decided as soon as an answer is seen to be right, and never again; if both are, the
preference decides. -/
def stage (pref : Choice K) : Nat → Decided K
  | 0 => fun _ _ _ _ => False
  | n + 1 => fun p ρ t b => stage pref n p ρ t b ∨
      (∀ b', ¬stage pref n p ρ t b') ∧ Seen L (stage pref n) p ρ t b ∧ (pref p ρ t = b ∨ ¬Seen L (stage pref n) p ρ t (!b))

variable {pref : Choice K}

theorem stage_mono {n m} (h : n ≤ m) {p ρ t b} (s : stage L pref n p ρ t b) : stage L pref m p ρ t b := by
  induction h with
  | refl => exact s
  | step _ ih => exact .inl ih

theorem stage_unique : ∀ {n p ρ t b b'}, stage L pref n p ρ t b → stage L pref n p ρ t b' → b = b' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro p ρ t b b' h h'
    rcases h with h | ⟨no, s, c⟩ <;> rcases h' with h' | ⟨no', s', c'⟩
    · exact ih h h'
    · exact (no' _ h).elim
    · exact (no _ h').elim
    · cases b <;> cases b' <;> simp_all

/-- What was decided was seen before. -/
theorem stage_seen : ∀ {n p ρ t b}, stage L pref n p ρ t b → ∃ m, Seen L (stage L pref m) p ρ t b := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro p ρ t b h
    rcases h with h | ⟨_, s, _⟩
    · exact ih h
    · exact ⟨n, s⟩

/-- If an answer is seen, one is decided. -/
theorem seen_stage {n p ρ t b} (s : Seen L (stage L pref n) p ρ t b) : ∃ b', stage L pref (n + 1) p ρ t b' := by
  by_cases e : ∃ b', stage L pref n p ρ t b'
  · obtain ⟨b', e⟩ := e; exact ⟨b', .inl e⟩
  · have no : ∀ b', ¬stage L pref n p ρ t b' := fun b' h => e ⟨b', h⟩
    by_cases c : Seen L (stage L pref n) p ρ t (!b)
    · refine ⟨pref p ρ t, .inr ⟨no, ?_, .inl rfl⟩⟩
      cases h : pref p ρ t <;> cases b <;> first | exact s | exact c
    · exact ⟨b, .inr ⟨no, s, .inr c⟩⟩

variable (L) in
open Classical in
/-- All that the strategy ever decides. -/
noncomputable def played (pref : Choice K) : Choice K := fun p ρ t => decide (∃ n, stage L pref n p ρ t true)

theorem played_eq {n p ρ t b} (h : stage L pref n p ρ t b) : played L pref p ρ t = b := by
  unfold played
  cases b with
  | true => simp only [decide_eq_true_eq]; exact ⟨n, h⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨m, h'⟩
    have := stage_unique (stage_mono (show n ≤ n + m by omega) h) (stage_mono (show m ≤ n + m by omega) h')
    cases this

theorem up {n m} (h : n ≤ m) : ∀ p ρ t b, stage L pref n p ρ t b → stage L pref m p ρ t b := fun _ _ _ _ => stage_mono h

mutual
/-- What gets known with all these choices is known at some stage already. -/
theorem goes_stage {p ρ t p' ρ' t'} : Goes L (byChoice (played L pref)) p ρ t p' ρ' t' → ∃ n, Goes L (stage L pref n) p ρ t p' ρ' t'
  | .var a => ⟨0, .var a⟩
  | .app a => (shows_stage a).imp fun _ => .app
  | .fix a => (shows_stage a).imp fun _ => .fix
  | .iteTrue a => (shows_stage a).imp fun _ => .iteTrue
  | .iteFalse a => (shows_stage a).imp fun _ => .iteFalse
  | .share => ⟨0, .share⟩
theorem shows_stage {p ρ t w} : Shows L (byChoice (played L pref)) p ρ t w → ∃ n, Shows L (stage L pref n) p ρ t w
  | .head s a => by
    obtain ⟨n, s⟩ := goes_stage s
    obtain ⟨m, a⟩ := shows_stage a
    exact ⟨n + m, .head (goes_mono (up (by omega)) s) (shows_mono (up (by omega)) a)⟩
  | .lam => ⟨0, .lam⟩
  | .nat => ⟨0, .nat⟩
  | .bool => ⟨0, .bool⟩
  | .succ a => (shows_stage a).imp fun _ => .succ
  | .pred a => (shows_stage a).imp fun _ => .pred
  | .isZero a => (shows_stage a).imp fun _ => .isZero
  | .left (l := l) (r := r) (t := t) a o s => by
    obtain ⟨n, a⟩ := known_stage a
    obtain ⟨b, d⟩ := seen_stage (t := .rtest l r t) (b := true) ⟨_, a, o⟩
    have e := played_eq d
    rw [show played L pref p ρ (.rtest l r t) = true from s] at e
    subst e
    exact ⟨n + 1, .left (known_mono (up (by omega)) a) o d⟩
  | .right (l := l) (r := r) (t := t) a o s => by
    obtain ⟨n, a⟩ := known_stage a
    obtain ⟨b, d⟩ := seen_stage (t := .rtest l r t) (b := false) ⟨_, a, o⟩
    have e := played_eq d
    rw [show played L pref p ρ (.rtest l r t) = false from s] at e
    subst e
    exact ⟨n + 1, .right (known_mono (up (by omega)) a) o d⟩
theorem known_stage {p ρ t} {J : Ival K} : Known L (byChoice (played L pref)) p ρ t J → ∃ n, Known L (stage L pref n) p ρ t J
  | .head s a => by
    obtain ⟨n, s⟩ := goes_stage s
    obtain ⟨m, a⟩ := known_stage a
    exact ⟨n + m, .head (goes_mono (up (by omega)) s) (known_mono (up (by omega)) a)⟩
  | .rat => ⟨0, .rat⟩
  | .known o => ⟨0, .known o⟩
  | .cons o a => (known_stage a).imp fun _ => .cons o
  | .tail o a => (known_stage a).imp fun _ => .tail o
  | .op a b hf => by
    obtain ⟨n, a⟩ := known_stage a
    obtain ⟨m, b⟩ := known_stage b
    exact ⟨n + m, .op (known_mono (up (by omega)) a) (known_mono (up (by omega)) b) hf⟩
  | .limit l a => (known_stage a).imp fun _ => .limit l
end

theorem seen_at {p ρ t b} (s : Seen L (byChoice (played L pref)) p ρ t b) : ∃ n, Seen L (stage L pref n) p ρ t b := by
  unfold Seen at *
  split at s
  · obtain ⟨J, a, o⟩ := s; obtain ⟨n, a⟩ := known_stage a; exact ⟨n, J, a, o⟩
  · obtain ⟨J, a, o⟩ := s; obtain ⟨n, a⟩ := known_stage a; exact ⟨n, J, a, o⟩
  · exact s.elim

theorem played_honest : Honest L (played L pref) := by
  intro p ρ t b s
  obtain ⟨n, s⟩ := seen_at s
  obtain ⟨b', d⟩ := seen_stage s
  rw [played_eq d]
  obtain ⟨m, s'⟩ := stage_seen d
  exact seen_mono (fun _ _ _ _ h => played_eq h) s'

/-- So there are honest choices. -/
theorem honest_exists : ∃ σ : Choice K, Honest L σ := ⟨played L (fun _ _ _ => true), played_honest⟩

/-- A program that converges strongly has choices with an answer for every ε: the same choices for all. -/
theorem answers {t : Term K} (h : Converges L t) : ∃ σ, Honest L σ ∧ ∀ ε, 0 < ε → ∃ J, Ask L σ ε [] .nil t J :=
  ⟨played L (fun _ _ _ => true), played_honest, complete.1 h _ played_honest⟩

/-- For every honest choice it is exactly one real number. -/
theorem one_real (hK : Complete K) (hL : ¬L) {t : Term K} (h : Converges L t) {σ : Choice K} (s : Honest L σ) :
    ∃ x, (∀ ε J, Ask L σ ε [] .nil t J → J.Has x) ∧ ∀ y, (∀ ε J, Ask L σ ε [] .nil t J → J.Has y) → y = x := by
  obtain ⟨x, hx⟩ := one_number (σ := σ) hK hL [] .nil t
  exact ⟨x, hx, fun y hy => only_one (complete.1 h σ s) hy hx⟩

/-! ### What converges -/

/-- A test ends, whichever intervals are found, once they are narrower than r - l. -/
theorem test_ends {σ : Choice K} (hσ : Honest L σ) {δ p ρ l r t} {J : Ival K} (a : Ask L σ δ (0 :: p) ρ t J) (h : δ < r - l) :
    Eval L σ p ρ (.rtest l r t) (.bool (σ p ρ (.rtest l r t))) := by
  have w := (ask_width a).2
  have s : ∃ b, Seen L (byChoice σ) p ρ (.rtest l r t) b := by
    by_cases o : J.hi < r
    · exact ⟨true, J, ask_known a, o⟩
    · exact ⟨false, J, ask_known a, by grind⟩
  obtain ⟨b, s⟩ := s
  have s := hσ _ _ _ _ s
  cases e : σ p ρ (.rtest l r t) with
  | true => rw [e] at s; obtain ⟨I, a, o⟩ := s; exact .left (known_ask a) o e
  | false => rw [e] at s; obtain ⟨I, a, o⟩ := s; exact .right (known_ask a) o e

theorem conv_test {σ : Choice K} (hσ : Honest L σ) {p ρ l r} {t : Term K} (lr : l < r) (h : Narrows L σ (0 :: p) ρ t) :
    Eval L σ p ρ (.rtest l r t) (.bool (σ p ρ (.rtest l r t))) := by
  obtain ⟨J, a⟩ := narrows_iff.1 h ((r - l) / 2) (by grind)
  exact test_ends hσ a (by grind)

theorem ask_after {σ : Choice K} {ε p ρ t p' ρ' t'} {J : Ival K} (h : Head L σ p ρ t p' ρ' t') : Ask L σ ε p ρ t J → Ask L σ ε p' ρ' t' J
  | .head h' a => by obtain ⟨rfl, rfl, rfl⟩ := head_unique h' h; exact a
  | .kept a o => .kept (ask_after h a) o
  | .rat _ => by cases h
  | .known _ _ => by cases h
  | .cons _ _ _ => by cases h
  | .tail _ _ _ => by cases h
  | .op _ _ _ _ => by cases h
  | .limit _ _ _ => by cases h

/-- A step that only finds out which program is meant changes nothing. -/
theorem conv_head {σ : Choice K} {p ρ t p' ρ' t'} (h : Head L σ p ρ t p' ρ' t') : Narrows L σ p ρ t ↔ Narrows L σ p' ρ' t' := by
  simp only [narrows_iff]
  exact ⟨fun n ε e => (n ε e).imp fun _ => ask_after h, fun n ε e => (n ε e).imp fun _ => .head h⟩

theorem conv_cons {σ : Choice K} {p ρ a b} {t : Term K} (hab : a ≤ b) (h : Narrows L σ (0 :: p) ρ t) : Narrows L σ p ρ (.cons a b t) := by
  rw [narrows_iff] at *
  intro ε e
  by_cases c : b - a ≤ ε
  · exact ⟨_, .known hab c⟩
  · have b0 : 0 < b - a := by grind
    have n0 : b - a ≠ 0 := by grind
    have e2 : 2 * ε / (b - a) * (b - a) = 2 * ε := by grind
    obtain ⟨J, r⟩ := h (2 * ε / (b - a)) (by
      by_cases o : 0 < 2 * ε / (b - a)
      · exact o
      · have := mul_mono (show 0 ≤ b - a by grind) (show 2 * ε / (b - a) ≤ 0 by grind)
        grind)
    exact ⟨_, cons_bits hab (by grind) r⟩

theorem conv_tail {σ : Choice K} {p ρ a b} {t : Term K} (hab : a < b) (h : Narrows L σ (0 :: p) ρ t) : Narrows L σ p ρ (.tail a b t) := by
  rw [narrows_iff] at *
  intro ε e
  have := OrderedRing.mul_pos (show 0 < b - a by grind) e
  obtain ⟨J, r⟩ := h ((b - a) * ε / 2) (by grind)
  exact ⟨_, tail_bits hab (by grind) r⟩

/-- f has narrow results for narrow arguments. How narrow may depend on where they are, that is on any first intervals A and B. -/
def Continuous (f : K → K → K) : Prop :=
  ∀ A B : Ival K, ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ I J : Ival K, (∃ x, A.Has x ∧ I.Has x) → (∃ y, B.Has y ∧ J.Has y) →
    I.hi - I.lo ≤ δ → J.hi - J.lo ≤ δ → ∃ M : Ival K, (∀ x y, I.Has x → J.Has y → M.Has (f x y)) ∧ M.hi - M.lo ≤ ε

theorem conv_op (hL : ¬L) {σ : Choice K} {f : K → K → K} (hf : Continuous f) {p ρ} {t u : Term K} (ht : Narrows L σ (0 :: p) ρ t)
    (hu : Narrows L σ (1 :: p) ρ u) : Narrows L σ p ρ (.op f t u) := by
  rw [narrows_iff] at *
  intro ε e
  obtain ⟨A, a⟩ := ht 1 (by grind)
  obtain ⟨B, b⟩ := hu 1 (by grind)
  obtain ⟨δ, d, h⟩ := hf A B ε e
  obtain ⟨I, i⟩ := ht δ d
  obtain ⟨J, j⟩ := hu δ d
  have meet : ∀ {ε δ p ρ} {t : Term K} {A I : Ival K}, Ask L σ ε p ρ t A → Ask L σ δ p ρ t I → ∃ x, A.Has x ∧ I.Has x := by
    intro ε δ p ρ t A I a i
    obtain ⟨x, h⟩ := common hL [A, I] (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨_, a⟩
      · exact ⟨_, i⟩)
    exact ⟨x, h A (by simp), h I (by simp)⟩
  obtain ⟨M, m, w⟩ := h I J (meet a i) (meet b j) (ask_width i).2 (ask_width j).2
  exact ⟨M, .op i j m w⟩

theorem add_continuous : Continuous (fun x y : K => x + y) := by
  intro _ _ ε e
  refine ⟨ε / 2, by grind, fun I J _ _ i j => ⟨⟨I.lo + J.lo, I.hi + J.hi⟩, ?_, by grind⟩⟩
  intro x y hx hy
  simp only [Ival.Has] at *
  grind

theorem square_pos (a : K) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind
theorem mul_near {C δ x d : K} (h : -C ≤ x ∧ x ≤ C) (h' : 0 ≤ d ∧ d ≤ δ) (c : 0 ≤ C) : -(C * δ) ≤ x * d ∧ x * d ≤ C * δ := by
  have := OrderedRing.mul_nonneg (show 0 ≤ C - x by grind) h'.1
  have := OrderedRing.mul_nonneg (show 0 ≤ C + x by grind) h'.1
  have := mul_mono c h'.2
  constructor <;> grind

theorem mul_continuous : Continuous (fun x y : K => x * y) := by
  intro A B ε e
  let C := A.lo * A.lo + A.hi * A.hi + B.lo * B.lo + B.hi * B.hi + 2
  have hC : C = A.lo * A.lo + A.hi * A.hi + B.lo * B.lo + B.hi * B.hi + 2 := rfl
  have s1 := square_pos A.lo; have s2 := square_pos A.hi; have s3 := square_pos B.lo; have s4 := square_pos B.hi
  have t1 := square_pos (A.lo + 1 / 2); have t2 := square_pos (A.hi - 1 / 2)
  have t3 := square_pos (B.lo + 1 / 2); have t4 := square_pos (B.hi - 1 / 2)
  have c : 0 < C := by grind
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : K, 0 < δ ∧ δ ≤ 1 ∧ 4 * (C * δ) ≤ ε := by
    have n0 : C ≠ 0 := by grind
    have q : C * (ε / (4 * C)) = ε / 4 := by grind
    have q0 : 0 < ε / (4 * C) := by
      by_cases o : 0 < ε / (4 * C)
      · exact o
      · have := mul_mono (Std.le_of_lt c) (show ε / (4 * C) ≤ 0 by grind); grind
    by_cases o : ε / (4 * C) ≤ 1
    · exact ⟨_, q0, o, by grind⟩
    · exact ⟨1, by grind, by grind, by have := mul_mono (Std.le_of_lt c) (show 1 ≤ ε / (4 * C) by grind); grind⟩
  refine ⟨δ, d0, fun I J ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ i j =>
    ⟨⟨I.lo * J.lo - 2 * (C * δ), I.lo * J.lo + 2 * (C * δ)⟩, fun x y hx hy => ?_, by grind⟩⟩
  simp only [Ival.Has] at *
  have h1 := mul_near (C := C) (δ := δ) (x := x) (d := y - J.lo) (by constructor <;> grind) (by constructor <;> grind) (by grind)
  have h2 := mul_near (C := C) (δ := δ) (x := J.lo) (d := x - I.lo) (by constructor <;> grind) (by constructor <;> grind) (by grind)
  constructor <;> grind
end

/-! ### Examples -/

theorem silent_both {σ : Choice Rat} {ε p ρ t J} :
    Ask False σ ε p ρ t J → t = omega ∨ (∃ ρ₁ ρ₂, ρ = .name omega ρ₁ ρ₂ ∧ t = .var 0) → False
  | .head h a, .inl e => silent_both a (by
      subst e; obtain ⟨_, h2, h3⟩ := head_unique h (.fix .lam); exact .inr ⟨_, _, h2, h3⟩)
  | .head h a, .inr e => silent_both a (by
      obtain ⟨_, _, e, e'⟩ := e; subst e e'; exact .inl (head_unique h (.var .name)).2.2)
  | .kept a _, e => silent_both a e
  | .rat _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
  | .known _ _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
  | .cons _ _ _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
  | .tail _ _ _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
  | .op _ _ _ _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
  | .limit _ _ _, e => by rcases e with h | ⟨_, _, _, h⟩ <;> cases h
/-- Ω has no answer, however little is asked. -/
theorem silent {σ : Choice Rat} {ε p ρ J} (a : Ask False σ ε p ρ omega J) : False := silent_both a (.inl rfl)

/-- tail [0, 1] (cons [-1, -1/2] Ω) -/
def below : Term Rat := .tail 0 1 (.cons (-1) (-1 / 2) omega)

/-- Its part gives one interval and then nothing more, and yet it is -1 exactly, since all of [-1, -1/2] is cut off. -/
theorem cut_off {σ : Choice Rat} {ε : Rat} (h : 0 ≤ ε) : Ask False σ ε [] .nil below ⟨-1, -1⟩ := by
  have e : ∀ x : Rat, x ≤ -1 / 2 → tailOf 0 1 x = -1 := by intro x h; unfold tailOf cut; grind
  have := Ask.tail (L := False) (σ := σ) (ε := ε) (p := []) (ρ := .nil) (a := 0) (b := 1) (by grind)
    (.known (ε := 1) (a := -1) (b := -1 / 2) (t := omega) (by grind) (by grind)) (by rw [e _ (by grind), e _ (by grind)]; grind)
  simp only [Ival.map] at this
  rw [e _ (by grind), e _ (by grind)] at this
  exact this

theorem part_width {σ : Choice Rat} {δ p ρ t J} : Ask False σ δ p ρ t J → t = .cons (-1) (-1 / 2) omega → 1 / 2 ≤ δ
  | .head h _, e => by subst e; cases h
  | .kept a o, e => by have := part_width a e; grind
  | .known _ w, e => by cases e; grind
  | .cons _ a _, e => by cases e; exact (silent a).elim
  | .rat _, e => by cases e
  | .tail _ _ _, e => by cases e
  | .op _ _ _ _, e => by cases e
  | .limit _ _ _, e => by cases e
/-- The part has no answer for the bits that are always enough for `tail` (`tail_bits`): a rule that asks for them finds nothing. -/
theorem fixed_bits_fail {σ : Choice Rat} {ε δ p ρ J} (h : 2 * δ ≤ (1 - 0) * ε) (e : ε < 1) :
    ¬Ask False σ δ p ρ (.cons (-1) (-1 / 2) omega) J := fun a => by have := part_width a rfl; grind

/-- `either` converges strongly, though it is 0 or 1 as its test answers. -/
theorem either_converges : Converges False either := by
  intro σ hσ
  have h : Narrows False σ [0, 0] .nil (.rat (1 / 2)) := narrows_iff.2 fun ε e => ⟨_, .rat (by grind)⟩
  have t := conv_test hσ (p := [0]) (l := 0) (r := 1) (by grind) h
  refine narrows_iff.2 fun ε e => ?_
  cases s : σ [0] .nil (.rtest 0 1 (.rat (1 / 2))) with
  | true => rw [s] at t; exact ⟨_, .head (.iteTrue t) (.rat (by grind))⟩
  | false => rw [s] at t; exact ⟨_, .head (.iteFalse t) (.rat (by grind))⟩

/-- One good strategy is not enough: if left leads to 0 and right to Ω, there are answers, but the program does not converge strongly. -/
def risky : Term Rat := .ite (.rtest 0 1 (.rat (1 / 2))) (.rat 0) omega
theorem risky_answers : ∃ σ, Honest False σ ∧ ∀ ε, 0 < ε → ∃ J, Ask False σ ε [] .nil risky J := by
  refine ⟨played False fun _ _ _ => true, played_honest, fun ε e => ⟨_, .head (.iteTrue (.left (.rat (ε := 0) (by grind)) (by grind) ?_)) (.rat (by grind))⟩⟩
  exact played_eq (n := 1) (.inr ⟨fun _ h => h, ⟨_, .rat, by grind⟩, .inl rfl⟩)
theorem risky_fails : ¬Converges False risky := by
  intro h
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : Choice Rat, Honest False σ ∧ σ [0] .nil (.rtest 0 1 (.rat (1 / 2))) = false := by
    let pref : Choice Rat := fun _ _ _ => false
    refine ⟨played False pref, played_honest, played_eq (n := 1) (.inr ⟨fun _ h => h, ⟨_, .rat, by grind⟩, .inl rfl⟩)⟩
  have r : Head False σ [] .nil risky [2] .nil omega := .iteFalse (.right (.rat (ε := 0) (by grind)) (by grind) hs)
  obtain ⟨J, a⟩ := narrows_iff.1 ((conv_head r).1 (h σ hσ)) 1 (by grind)
  exact silent a

theorem small {ε : Rat} (h : 0 < ε) : ∃ n, (half n : Rat) ≤ ε := by
  refine ⟨ε.den, ?_⟩
  have two : ∀ n : Nat, (n : Rat) ≤ 2 ^ n ∧ (1 : Rat) ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => constructor <;> grind
    | succ n ih => have : (2 : Rat) ^ (n + 1) = 2 ^ n * 2 := by grind
                   constructor <;> grind
  have eq : (ε.num : Rat) / ε.den = ε := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have den : (0 : Rat) < ε.den := by exact_mod_cast ε.den_pos
  have eq : ε * ε.den = ε.num := by grind
  have num : (1 : Rat) ≤ ε.num := by
    have p : (0 : Rat) < ε.num := by rw [← eq]; exact OrderedRing.mul_pos h den
    have : 0 < ε.num := by exact_mod_cast p
    exact_mod_cast (show 1 ≤ ε.num by omega)
  have := mul_mono (Std.le_of_lt h) (two ε.den).1
  have p := Ball.pow_pos (K := Rat) ε.den
  refine Ball.le_of_mul p ?_
  have : (2 : Rat) ^ ε.den ≠ 0 := by grind
  unfold half
  grind

/-- A program that never ends, and converges. -/
theorem top_converges : Converges False top := by
  intro σ _
  refine narrows_iff.2 fun ε e => ?_
  obtain ⟨n, h⟩ : ∃ n, (half n : Rat) ≤ ε := small e
  obtain ⟨J, a⟩ := top_answers σ n []
  exact ⟨J, .kept a h⟩

end Edoxa.Lrt
