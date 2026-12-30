/-
**Conservativity**: a program of LRT without the new constructs says in the amended language (Lrt.lean) what it says in LRT.

LRT is here as in the papers of Marcial-Romero and others (2009, 2012, 2014): `Step`, one step on terms, with substitution, call by name; tests may answer either
way where both answers are right, each time anew. The amended language has environments, addresses, answers that are remembered,
and numbers that are asked for within an ε. `Plain n t`: t is a program of LRT.

* `same_bool`, `same_nat`   LRT reaches a truth value, or a natural number, if and only if the amended language gives it for some answers of the tests
* `reached`     if LRT comes to cons [a, b] t', there is an answer in [a, b], no wider than it
* `answered`    if J is an answer, LRT comes, for each δ > 0, to a cons whose interval is in J but for δ. The δ is there because LRT comes
                to an end point only in the limit, by cons L (cons L (...)), where tail gives it at once (`point`)

On the way: `tail_part`, the rule of LRT for intervals that overlap is right; `big_back` and `big_reach`, small steps and big ones find the
same; `big_found`, environments do the work of substitution; `shows_mem`, `known_mem`: **without `let` no address is met twice in a run, so
to remember the answers of the tests changes nothing**.

The rule `part` is missing in the printed lists of rules of 2009, 2012 and 2014 (the later two define a ↑ b for it and do not use it). The program printed in the paper of 2009
has it (`evaluacion`), and so has Real PCF (Escardo 1996). Without it LRT says nothing about tail [a, b] M if M is a or b and its intervals always lie on both sides. The lists
want a and b to differ in the rule `inside`; here they may be equal, and the result is cons [-1, 1]. Terms have no types here: the theorems hold for those that have one, and for the others.
Assumed is that K is an ordered field, and in one direction that 2^-n becomes as small as one likes (`Within`).
-/
import EdoxaProofs.LrtComplete
import EdoxaProofs.LrtTails
namespace Edoxa.Lrt
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false

/-! ### The programs of LRT -/

/-- A program of LRT whose free variables are below n: PCF with cons, tail and rtest, intervals in [-1, 1]. -/
def Plain : Nat → Term K → Prop
  | n, .var i => i < n
  | n, .lam t => Plain (n + 1) t
  | n, .app t u => Plain n t ∧ Plain n u
  | n, .fix t => Plain n t
  | _, .nat _ => True
  | _, .bool _ => True
  | n, .succ t => Plain n t
  | n, .pred t => Plain n t
  | n, .isZero t => Plain n t
  | n, .ite c t u => Plain n c ∧ Plain n t ∧ Plain n u
  | n, .cons a b t => (-1 ≤ a ∧ a ≤ b ∧ b ≤ 1) ∧ Plain n t
  | n, .tail a b t => (-1 ≤ a ∧ a < b ∧ b ≤ 1) ∧ Plain n t
  | n, .rtest l r t => l < r ∧ Plain n t
  | _, .rat _ => False
  | _, .op _ _ _ => False
  | _, .share _ _ => False
  | _, .limit _ => False

/-- The variable k + i of t becomes f i, which has no free variables. -/
def inst (f : Nat → Term K) : Nat → Term K → Term K
  | k, .var i => if i < k then .var i else f (i - k)
  | k, .lam t => .lam (inst f (k + 1) t)
  | k, .app t u => .app (inst f k t) (inst f k u)
  | k, .fix t => .fix (inst f k t)
  | _, .nat n => .nat n
  | _, .bool b => .bool b
  | k, .succ t => .succ (inst f k t)
  | k, .pred t => .pred (inst f k t)
  | k, .isZero t => .isZero (inst f k t)
  | k, .ite c t u => .ite (inst f k c) (inst f k t) (inst f k u)
  | k, .cons a b t => .cons a b (inst f k t)
  | k, .tail a b t => .tail a b (inst f k t)
  | k, .rtest l r t => .rtest l r (inst f k t)
  | _, .rat q => .rat q
  | k, .op g t u => .op g (inst f k t) (inst f k u)
  | k, .share t u => .share (inst f k t) (inst f (k + 1) u)
  | k, .limit t => .limit (inst f k t)

/-- The first variable is u. -/
def push (u : Term K) (f : Nat → Term K) : Nat → Term K
  | 0 => u
  | i + 1 => f i
/-- t[u/x] for the variable x that a `lam` binds in t. -/
def put (u t : Term K) : Term K := inst (push u .var) 0 t

/-- cons L (cons L (...)), the number -1, and cons R (cons R (...)), the number 1. -/
def lows : Term K := .fix (.lam (.cons (-1) 0 (.var 0)))
def highs : Term K := .fix (.lam (.cons 0 1 (.var 0)))

/-- One step of LRT. -/
inductive Step : Term K → Term K → Prop where
  -- PCF, call by name
  | beta {t u} : Step (.app (.lam t) u) (put u t)
  | fix {t} : Step (.fix t) (.app t (.fix t))
  | app {t t' u} : Step t t' → Step (.app t u) (.app t' u)
  | iteTrue {t u} : Step (.ite (.bool true) t u) t
  | iteFalse {t u} : Step (.ite (.bool false) t u) u
  | ite {c c' t u} : Step c c' → Step (.ite c t u) (.ite c' t u)
  | succNat {n} : Step (.succ (.nat n)) (.nat (n + 1))
  | succ {t t'} : Step t t' → Step (.succ t) (.succ t')
  | predNat {n} : Step (.pred (.nat n)) (.nat (n - 1))
  | pred {t t'} : Step t t' → Step (.pred t) (.pred t')
  | zeroNat {n} : Step (.isZero (.nat n)) (.bool (n == 0))
  | isZero {t t'} : Step t t' → Step (.isZero t) (.isZero t')
  -- the real numbers
  | glue {a b c d t} : Step (.cons a b (.cons c d t)) (.cons (consOf a b c) (consOf a b d) t)
  | cons {a b t t'} : Step t t' → Step (.cons a b t) (.cons a b t')
  | low {a b c d t} : d ≤ a → Step (.tail a b (.cons c d t)) lows
  | high {a b c d t} : b ≤ c → Step (.tail a b (.cons c d t)) highs
  /-- [c, d] is in [a, b] -/
  | inside {a b c d t} : a ≤ c → d ≤ b → Step (.tail a b (.cons c d t)) (.cons (tailOf a b c) (tailOf a b d) t)
  /-- a part of it is: with e the part that both have, it is cons (e \ [a, b]) (tail (e \ [c, d]) t), since tailOf cuts off -/
  | part {a b c d t} : a < d → c < b → c < a ∨ b < d →
      Step (.tail a b (.cons c d t)) (.cons (tailOf a b c) (tailOf a b d) (.tail (tailOf c d a) (tailOf c d b) t))
  | tail {a b t t'} : Step t t' → Step (.tail a b t) (.tail a b t')
  | left {l r a b t} : b < r → Step (.rtest l r (.cons a b t)) (.bool true)
  | right {l r a b t} : l < a → Step (.rtest l r (.cons a b t)) (.bool false)
  | rtest {l r t t'} : Step t t' → Step (.rtest l r t) (.rtest l r t')

inductive Steps : Term K → Term K → Prop where
  | refl {t} : Steps t t
  | step {t u v} : Step t u → Steps u v → Steps t v

theorem Steps.trans {t u v : Term K} (h : Steps t u) (h' : Steps u v) : Steps t v := by
  induction h with
  | refl => exact h'
  | step s _ ih => exact .step s (ih h')
theorem Steps.one {t u : Term K} (h : Step t u) : Steps t u := .step h .refl
theorem Steps.lift {f : Term K → Term K} (hf : ∀ {t u}, Step t u → Step (f t) (f u)) {t u} (h : Steps t u) : Steps (f t) (f u) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (hf s) ih

/-! ### Substitution -/

theorem plain_up {t : Term K} : ∀ {n m}, n ≤ m → Plain n t → Plain m t := by
  induction t with
  | var i => intro n m h p; exact Nat.lt_of_lt_of_le p h
  | lam t ih => intro n m h p; exact ih (by omega) p
  | app t u iht ihu => intro n m h p; exact ⟨iht h p.1, ihu h p.2⟩
  | ite c t u ihc iht ihu => intro n m h p; exact ⟨ihc h p.1, iht h p.2.1, ihu h p.2.2⟩
  | cons a b t ih => intro n m h p; exact ⟨p.1, ih h p.2⟩
  | tail a b t ih => intro n m h p; exact ⟨p.1, ih h p.2⟩
  | rtest a b t ih => intro n m h p; exact ⟨p.1, ih h p.2⟩
  | fix t ih => intro n m h p; exact ih h p
  | succ t ih => intro n m h p; exact ih h p
  | pred t ih => intro n m h p; exact ih h p
  | isZero t ih => intro n m h p; exact ih h p
  | nat => intros; trivial
  | bool => intros; trivial
  | rat => intro n m h p; exact p
  | op => intro n m h p; exact p
  | share => intro n m h p; exact p
  | limit => intro n m h p; exact p

theorem inst_plain {f : Nat → Term K} {n} (hf : ∀ i, i < n → Plain 0 (f i)) {t : Term K} : ∀ {k}, Plain (k + n) t → Plain k (inst f k t) := by
  induction t with
  | var i =>
    intro k p
    simp only [inst]
    split
    · assumption
    · exact plain_up (Nat.zero_le _) (hf _ (by simp only [Plain] at p; omega))
  | lam t ih => intro k p; exact ih (k := k + 1) (by simp only [Plain] at p; rwa [Nat.add_right_comm] at p)
  | app t u iht ihu => intro k p; exact ⟨iht p.1, ihu p.2⟩
  | ite c t u ihc iht ihu => intro k p; exact ⟨ihc p.1, iht p.2.1, ihu p.2.2⟩
  | cons a b t ih => intro k p; exact ⟨p.1, ih p.2⟩
  | tail a b t ih => intro k p; exact ⟨p.1, ih p.2⟩
  | rtest a b t ih => intro k p; exact ⟨p.1, ih p.2⟩
  | fix t ih => intro k p; exact ih (k := k) p
  | succ t ih => intro k p; exact ih (k := k) p
  | pred t ih => intro k p; exact ih (k := k) p
  | isZero t ih => intro k p; exact ih (k := k) p
  | nat => intros; trivial
  | bool => intros; trivial
  | rat => intro k p; exact p
  | op => intro k p; exact p
  | share => intro k p; exact p
  | limit => intro k p; exact p

theorem inst_id {f : Nat → Term K} {t : Term K} : ∀ {k}, Plain k t → inst f k t = t := by
  induction t with
  | var i => intro k p; simp only [Plain] at p; simp [inst, p]
  | lam t ih => intro k p; simp only [inst, ih (k := k + 1) p]
  | app t u iht ihu => intro k p; simp only [inst, iht p.1, ihu p.2]
  | ite c t u ihc iht ihu => intro k p; simp only [inst, ihc p.1, iht p.2.1, ihu p.2.2]
  | cons a b t ih => intro k p; simp only [inst, ih p.2]
  | tail a b t ih => intro k p; simp only [inst, ih p.2]
  | rtest a b t ih => intro k p; simp only [inst, ih p.2]
  | fix t ih => intro k p; simp only [inst, ih (k := k) p]
  | succ t ih => intro k p; simp only [inst, ih (k := k) p]
  | pred t ih => intro k p; simp only [inst, ih (k := k) p]
  | isZero t ih => intro k p; simp only [inst, ih (k := k) p]
  | nat => intros; rfl
  | bool => intros; rfl
  | rat => intro k p; exact p.elim
  | op => intro k p; exact p.elim
  | share => intro k p; exact p.elim
  | limit => intro k p; exact p.elim

theorem inst_put {f : Nat → Term K} {u : Term K} {n} (hf : ∀ i, i < n → Plain 0 (f i)) {t : Term K} :
    ∀ {k}, Plain (k + n + 1) t → inst (push u .var) k (inst f (k + 1) t) = inst (push u f) k t := by
  induction t with
  | var i =>
    intro k p
    simp only [Plain] at p
    by_cases h : i < k
    · simp [inst, h, show i < k + 1 by omega]
    · by_cases e : i = k
      · subst e; simp [inst, push]
      · obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
        have : k + 1 + j - k = j + 1 := by omega
        simp only [inst, show ¬(k + 1 + j < k + 1) by omega, show ¬(k + 1 + j < k) by omega, ite_false, this, push, Nat.add_sub_cancel_left]
        exact inst_id (plain_up (Nat.zero_le _) (hf j (by omega)))
  | lam t ih => intro k p; simp only [inst]; rw [ih (k := k + 1) (by simp only [Plain] at p; exact plain_up (by omega) p)]
  | app t u iht ihu => intro k p; simp only [inst, iht p.1, ihu p.2]
  | ite c t u ihc iht ihu => intro k p; simp only [inst, ihc p.1, iht p.2.1, ihu p.2.2]
  | cons a b t ih => intro k p; simp only [inst, ih p.2]
  | tail a b t ih => intro k p; simp only [inst, ih p.2]
  | rtest a b t ih => intro k p; simp only [inst, ih p.2]
  | fix t ih => intro k p; simp only [inst, ih (k := k) p]
  | succ t ih => intro k p; simp only [inst, ih (k := k) p]
  | pred t ih => intro k p; simp only [inst, ih (k := k) p]
  | isZero t ih => intro k p; simp only [inst, ih (k := k) p]
  | nat => intros; rfl
  | bool => intros; rfl
  | rat => intro k p; exact p.elim
  | op => intro k p; exact p.elim
  | share => intro k p; exact p.elim
  | limit => intro k p; exact p.elim

theorem put_plain {u t : Term K} (hu : Plain 0 u) (h : Plain 1 t) : Plain 0 (put u t) := by
  refine inst_plain (n := 1) (fun i hi => ?_) h
  have : i = 0 := by omega
  subst this; exact hu

/-! ### Intervals -/

theorem cons_plain {a b x : K} (h1 : -1 ≤ x) (h2 : x ≤ 1) : consOf a b x = ((b - a) * x + a + b) / 2 := by
  simp only [consOf, cut_id h1 h2]
theorem tail_in (a b x : K) : -1 ≤ tailOf a b x ∧ tailOf a b x ≤ 1 := cut_in _

/-- (ab)c = a(bc) -/
theorem cons_cons {a b c d : K} (hcd : -1 ≤ c ∧ c ≤ d ∧ d ≤ 1) (x : K) :
    consOf a b (consOf c d x) = consOf (consOf a b c) (consOf a b d) x := by
  have h := cons_in hcd.2.1 x
  rw [cons_plain (a := a) (x := consOf c d x) (by grind) (by grind), cons_plain (a := a) (x := c) (by grind) (by grind),
    cons_plain (a := a) (x := d) (by grind) (by grind)]
  simp only [consOf]
  grind

/-- What `tail` gives: -1 below a, 1 above b, and between them the y that cons takes to x. -/
theorem tail_cases {a b : K} (hab : a < b) (x : K) :
    (x ≤ a ∧ tailOf a b x = -1) ∨ (b ≤ x ∧ tailOf a b x = 1) ∨
      (a ≤ x ∧ x ≤ b ∧ (b - a) * tailOf a b x = 2 * x - a - b) := by
  have ne : b - a ≠ 0 := by grind
  have e : (b - a) * ((2 * x - a - b) / (b - a)) = 2 * x - a - b := by grind
  by_cases h1 : x ≤ a
  · left; refine ⟨h1, ?_⟩
    have := div_mono (a := b - a) (x := 2 * x - a - b) (y := -(b - a)) (by grind) (by grind)
    have : -(b - a) / (b - a) = -1 := by grind
    exact cut_low (by grind)
  · by_cases h2 : b ≤ x
    · right; left; refine ⟨h2, ?_⟩
      have := div_mono (a := b - a) (x := b - a) (y := 2 * x - a - b) (by grind) (by grind)
      have : (b - a) / (b - a) = 1 := by grind
      exact cut_high (by grind)
    · right; right; refine ⟨by grind, by grind, ?_⟩
      have h3 := div_mono (a := b - a) (x := 2 * x - a - b) (y := b - a) (by grind) (by grind)
      have h4 := div_mono (a := b - a) (x := -(b - a)) (y := 2 * x - a - b) (by grind) (by grind)
      have : (b - a) / (b - a) = 1 := by grind
      have : -(b - a) / (b - a) = -1 := by grind
      rw [show tailOf a b x = (2 * x - a - b) / (b - a) from cut_id (by grind) (by grind)]
      exact e

theorem tail_low {a b x : K} (hab : a < b) (h : x ≤ a) : tailOf a b x = -1 := by
  rcases tail_cases hab x with ⟨_, e⟩ | ⟨h', _⟩ | ⟨h', _, e⟩
  · exact e
  · grind
  · have : x = a := by grind
    subst this; have : x - b ≠ 0 := by grind
    grind
theorem tail_high {a b x : K} (hab : a < b) (h : b ≤ x) : tailOf a b x = 1 := by
  rcases tail_cases hab x with ⟨h', _⟩ | ⟨_, e⟩ | ⟨_, h', e⟩
  · grind
  · exact e
  · have : x = b := by grind
    subst this; have : x - a ≠ 0 := by grind
    grind
theorem mul_cancel {a x y : K} (h : 0 < a) (e : a * x = a * y) : x = y := by
  have : a ≠ 0 := by grind
  grind

theorem tail_lt {a b c d : K} (hcd : c < d) (hab : a < b) (h1 : a < d) (h2 : c < b) : tailOf c d a < tailOf c d b := by
  have m : ¬tailOf c d a < tailOf c d b → (d - c) * tailOf c d b ≤ (d - c) * tailOf c d a := fun h => mul_mono (by grind) (by grind)
  by_cases h : tailOf c d a < tailOf c d b
  · exact h
  · have m := m h
    rcases tail_cases hcd a with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rcases tail_cases hcd b with ⟨_, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩ <;>
      rw [e, e'] at m <;> grind

/-- The interval of rule `part` (and of `inside`, where the inner tail does nothing) is right: what is cut off twice was cut off anyway. -/
theorem tail_part {a b c d : K} (hab : a < b) (hcd : -1 ≤ c ∧ c < d ∧ d ≤ 1) (h1 : a < d) (h2 : c < b) (x : K) :
    tailOf a b (consOf c d x) = consOf (tailOf a b c) (tailOf a b d) (tailOf (tailOf c d a) (tailOf c d b) x) := by
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, (b - a) * tailOf a b c = 2 * p - a - b ∧ (d - c) * tailOf c d a = 2 * p - c - d ∧ (p = a ∧ c ≤ a ∨ p = c ∧ a ≤ c) := by
    have e1 := tail_cases hab c
    have e2 := tail_cases hcd.2.1 a
    by_cases h : c ≤ a
    · exact ⟨a, by grind, by grind, by grind⟩
    · exact ⟨c, by grind, by grind, by grind⟩
  obtain ⟨q, q1, q2, q3⟩ : ∃ q, (b - a) * tailOf a b d = 2 * q - a - b ∧ (d - c) * tailOf c d b = 2 * q - c - d ∧ (q = b ∧ b ≤ d ∨ q = d ∧ d ≤ b) := by
    have e1 := tail_cases hab d
    have e2 := tail_cases hcd.2.1 b
    by_cases h : b ≤ d
    · exact ⟨b, by grind, by grind, by grind⟩
    · exact ⟨d, by grind, by grind, by grind⟩
  have pq : p < q := by grind
  have u1 := tail_in c d a
  have v1 := tail_in c d b
  have dc : 0 < d - c := by grind
  have uv := tail_lt hcd.2.1 hab h1 h2
  have t := tail_cases uv x
  have ti := tail_in (tailOf c d a) (tailOf c d b) x
  have X : 2 * consOf c d x = (d - c) * cut x + c + d := by simp only [consOf]; grind
  have k1 := tail_cases hab (consOf c d x)
  have xi := cons_in (show c ≤ d by grind) x
  -- (b - a) (tail X) is 2 X - a - b for X moved into [a, b]
  have k : ∀ y, a ≤ y → y ≤ b → (consOf c d x ≤ y → y = a ∨ consOf c d x = y) → (y ≤ consOf c d x → y = b ∨ consOf c d x = y) →
      (b - a) * tailOf a b (consOf c d x) = 2 * y - a - b := by
    intro y ya yb l g
    rcases k1 with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e⟩
    · have : y = a := by grind
      rw [e, this]; grind
    · have : y = b := by grind
      rw [e, this]; grind
    · have : consOf c d x = y := by grind
      rw [e, this]
  apply mul_cancel (a := b - a) (by grind)
  rw [cons_plain ti.1 ti.2]
  have y1 := cut_in x
  generalize tailOf (tailOf c d a) (tailOf c d b) x = T at *
  generalize tailOf a b c = P at *
  generalize tailOf a b d = Q at *
  generalize tailOf c d a = u at *
  generalize tailOf c d b = v at *
  have goal : (b - a) * (((Q - P) * T + P + Q) / 2) = (q - p) * T + p + q - a - b := by
    have : (b - a) * (((Q - P) * T + P + Q) / 2) = (((b - a) * Q - (b - a) * P) * T + (b - a) * P + (b - a) * Q) / 2 := by grind
    rw [this, p1, q1]; grind
  rw [goal]
  rcases t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e⟩
  · have := mul_mono (a := d - c) (x := cut x) (y := u) (by grind) (by have := cut_mono h; rwa [cut_id u1.1 u1.2] at this)
    subst e; rw [k p (by grind) (by grind) (by grind) (by grind)]; grind
  · have := mul_mono (a := d - c) (x := v) (y := cut x) (by grind) (by have := cut_mono h; rwa [cut_id v1.1 v1.2] at this)
    subst e; rw [k q (by grind) (by grind) (by grind) (by grind)]; grind
  · have cx : cut x = x := cut_id (by grind) (by grind)
    rw [cx] at X
    have l1 := mul_mono (a := d - c) (by grind) h
    have l2 := mul_mono (a := d - c) (by grind) h'
    have m : (d - c) * ((v - u) * T) = (d - c) * (2 * x - u - v) := by rw [e]
    have m1 : (d - c) * ((v - u) * T) = ((d - c) * v - (d - c) * u) * T := by grind
    rw [m1, p2, q2] at m
    have m2 : (q - p) * T = 2 * consOf c d x - p - q := by grind
    rw [m2, k (consOf c d x) (by grind) (by grind) (by grind) (by grind)]; grind
theorem tail_inside {a b c d : K} (hab : a < b) (hcd : -1 ≤ c ∧ c ≤ d ∧ d ≤ 1) (h1 : a ≤ c) (h2 : d ≤ b) (x : K) :
    tailOf a b (consOf c d x) = consOf (tailOf a b c) (tailOf a b d) x := by
  have ti := fun y => tail_in a b y
  have := cons_in hcd.2.1 x
  apply mul_cancel (a := b - a) (by grind)
  have e1 := tail_cases hab (consOf c d x)
  have e2 := tail_cases hab c
  have e3 := tail_cases hab d
  have f1 : (b - a) * tailOf a b (consOf c d x) = 2 * consOf c d x - a - b := by grind
  have f2 : (b - a) * tailOf a b c = 2 * c - a - b := by grind
  have f3 : (b - a) * tailOf a b d = 2 * d - a - b := by grind
  rw [f1]; simp only [consOf]
  generalize tailOf a b c = p at *
  generalize tailOf a b d = q at *
  generalize cut x = z at *
  grind

/-! ### The run, without addresses and environments -/

inductive Res (K : Type) where
  | nat (n : Nat)
  | bool (b : Bool)
  | fn (t : Term K)
  | real (J : Ival K)

/-- `Big t w`: t has the value w; or, for a real number, it gets known that t is in w. The tests answer as they like. -/
inductive Big : Term K → Res K → Prop where
  | nat {n} : Big (.nat n) (.nat n)
  | bool {b} : Big (.bool b) (.bool b)
  | lam {t} : Big (.lam t) (.fn t)
  | app {t u b w} : Big t (.fn b) → Big (put u b) w → Big (.app t u) w
  | fix {t b w} : Big t (.fn b) → Big (put (.fix t) b) w → Big (.fix t) w
  | iteTrue {c t u w} : Big c (.bool true) → Big t w → Big (.ite c t u) w
  | iteFalse {c t u w} : Big c (.bool false) → Big u w → Big (.ite c t u) w
  | succ {t n} : Big t (.nat n) → Big (.succ t) (.nat (n + 1))
  | pred {t n} : Big t (.nat n) → Big (.pred t) (.nat (n - 1))
  | isZero {t n} : Big t (.nat n) → Big (.isZero t) (.bool (n == 0))
  | left {l r t J} : Big t (.real J) → J.hi < r → Big (.rtest l r t) (.bool true)
  | right {l r t J} : Big t (.real J) → l < J.lo → Big (.rtest l r t) (.bool false)
  | known {a b t} : a ≤ b → Big (.cons a b t) (.real ⟨a, b⟩)
  | cons {a b t J} : a ≤ b → Big t (.real J) → Big (.cons a b t) (.real (J.map (consOf a b)))
  | tail {a b t J} : a < b → Big t (.real J) → Big (.tail a b t) (.real (J.map (tailOf a b)))

/-- w' says all that w says. -/
def Res.Le : Res K → Res K → Prop
  | .real J', .real J => J.lo ≤ J'.lo ∧ J'.hi ≤ J.hi
  | w', w => w' = w
theorem Res.le_refl : ∀ w : Res K, w.Le w
  | .real _ => ⟨by grind, by grind⟩
  | .nat _ => rfl
  | .bool _ => rfl
  | .fn _ => rfl
theorem le_fn {w : Res K} {b} (h : w.Le (.fn b)) : w = .fn b := by cases w <;> simp_all [Res.Le]
theorem le_nat {w : Res K} {b} (h : w.Le (.nat b)) : w = .nat b := by cases w <;> simp_all [Res.Le]
theorem le_bool {w : Res K} {b} (h : w.Le (.bool b)) : w = .bool b := by cases w <;> simp_all [Res.Le]
theorem le_real {w : Res K} {J} (h : w.Le (.real J)) : ∃ J', w = .real J' ∧ J.lo ≤ J'.lo ∧ J'.hi ≤ J.hi := by
  cases w <;> simp_all [Res.Le]

theorem step_plain {t t' : Term K} (h : Step t t') : Plain 0 t → Plain 0 t' := by
  induction h with
  | beta => intro p; exact put_plain p.2 p.1
  | fix => intro p; exact ⟨p, p⟩
  | app _ ih => intro p; exact ⟨ih p.1, p.2⟩
  | iteTrue => intro p; exact p.2.1
  | iteFalse => intro p; exact p.2.2
  | ite _ ih => intro p; exact ⟨ih p.1, p.2⟩
  | succNat => intros; trivial
  | succ _ ih => intro p; exact ih p
  | predNat => intros; trivial
  | pred _ ih => intro p; exact ih p
  | zeroNat => intros; trivial
  | isZero _ ih => intro p; exact ih p
  | @glue a b c d t =>
    intro p
    have h1 := cons_in p.1.2.1 c
    have h2 := cons_in p.1.2.1 d
    have h3 := cons_mono (a := a) (b := b) p.1.2.1 p.2.1.2.1
    have := p.1
    exact ⟨⟨by grind, h3, by grind⟩, p.2.2⟩
  | cons _ ih => intro p; exact ⟨p.1, ih p.2⟩
  | low => intro _; exact ⟨⟨by grind, by grind, by grind⟩, Nat.zero_lt_one⟩
  | high => intro _; exact ⟨⟨by grind, by grind, by grind⟩, Nat.zero_lt_one⟩
  | inside => intro p; exact ⟨⟨(tail_in _ _ _).1, tail_mono p.1.2.1 p.2.1.2.1, (tail_in _ _ _).2⟩, p.2.2⟩
  | part h1 h2 h3 =>
    intro p
    exact ⟨⟨(tail_in _ _ _).1, tail_mono p.1.2.1 p.2.1.2.1, (tail_in _ _ _).2⟩,
      ⟨(tail_in _ _ _).1, tail_lt (by have := p.1; grind) p.1.2.1 h1 h2, (tail_in _ _ _).2⟩, p.2.2⟩
  | tail _ ih => intro p; exact ⟨p.1, ih p.2⟩
  | left => intros; trivial
  | right => intros; trivial
  | rtest _ ih => intro p; exact ⟨p.1, ih p.2⟩
theorem steps_plain {t t' : Term K} (h : Steps t t') : Plain 0 t → Plain 0 t' := by
  induction h with
  | refl => exact id
  | step s _ ih => exact fun p => ih (step_plain s p)

/-! ### What LRT reaches gets known -/

theorem lows_known {t w} (h : Big t w) : (t = lows ∨ t = (.cons (-1) 0 lows : Term K)) → ∀ J, w = .real J → J.lo ≤ -1 ∧ -1 ≤ J.hi := by
  induction h with
  | fix h h' _ ih =>
    rintro (e | e) J hw
    · cases e; cases h; exact ih (.inr rfl) J hw
    · cases e
  | known => rintro (e | e) J hw <;> cases e; cases hw; constructor <;> grind
  | @cons a b t J _ _ ih =>
    rintro (e | e) I hw <;> cases e; cases hw
    have := ih (.inl rfl) J rfl
    have h1 := cons_mono (a := (-1 : K)) (b := 0) (by grind) this.1
    have h2 := cons_mono (a := (-1 : K)) (b := 0) (by grind) this.2
    have : consOf (-1 : K) 0 (-1) = -1 := by rw [cons_plain (by grind) (by grind)]; grind
    simp only [Ival.map]; constructor <;> grind
  | _ => rintro (e | e) <;> cases e
theorem highs_known {t w} (h : Big t w) : (t = highs ∨ t = (.cons 0 1 highs : Term K)) → ∀ J, w = .real J → J.lo ≤ 1 ∧ 1 ≤ J.hi := by
  induction h with
  | fix h h' _ ih =>
    rintro (e | e) J hw
    · cases e; cases h; exact ih (.inr rfl) J hw
    · cases e
  | known => rintro (e | e) J hw <;> cases e; cases hw; constructor <;> grind
  | @cons a b t J _ _ ih =>
    rintro (e | e) I hw <;> cases e; cases hw
    have := ih (.inl rfl) J rfl
    have h1 := cons_mono (a := (0 : K)) (b := 1) (by grind) this.1
    have h2 := cons_mono (a := (0 : K)) (b := 1) (by grind) this.2
    have : consOf (0 : K) 1 1 = 1 := by rw [cons_plain (by grind) (by grind)]; grind
    simp only [Ival.map]; constructor <;> grind
  | _ => rintro (e | e) <;> cases e

/-- What a program tells after a step it tells before it. -/
theorem big_back {t t' : Term K} (h : Step t t') : Plain 0 t → ∀ w, Big t' w → ∃ w', Big t w' ∧ w'.Le w := by
  induction h with
  | beta => intro _ w h; exact ⟨w, .app .lam h, w.le_refl⟩
  | fix => intro _ w h; cases h with | app h h' => exact ⟨w, .fix h h', w.le_refl⟩
  | app _ ih =>
    intro p w h
    cases h with
    | app h h' =>
      obtain ⟨v, a, e⟩ := ih p.1 _ h
      cases le_fn e
      exact ⟨w, .app a h', w.le_refl⟩
  | iteTrue => intro _ w h; exact ⟨w, .iteTrue .bool h, w.le_refl⟩
  | iteFalse => intro _ w h; exact ⟨w, .iteFalse .bool h, w.le_refl⟩
  | ite _ ih =>
    intro p w h
    cases h with
    | iteTrue h h' => obtain ⟨v, a, e⟩ := ih p.1 _ h; cases le_bool e; exact ⟨w, .iteTrue a h', w.le_refl⟩
    | iteFalse h h' => obtain ⟨v, a, e⟩ := ih p.1 _ h; cases le_bool e; exact ⟨w, .iteFalse a h', w.le_refl⟩
  | succNat => intro _ w h; cases h; exact ⟨_, .succ .nat, Res.le_refl _⟩
  | predNat => intro _ w h; cases h; exact ⟨_, .pred .nat, Res.le_refl _⟩
  | zeroNat => intro _ w h; cases h; exact ⟨_, .isZero .nat, Res.le_refl _⟩
  | succ _ ih => intro p w h; cases h with | succ h => obtain ⟨v, a, e⟩ := ih p _ h; cases le_nat e; exact ⟨_, .succ a, Res.le_refl _⟩
  | pred _ ih => intro p w h; cases h with | pred h => obtain ⟨v, a, e⟩ := ih p _ h; cases le_nat e; exact ⟨_, .pred a, Res.le_refl _⟩
  | isZero _ ih => intro p w h; cases h with | isZero h => obtain ⟨v, a, e⟩ := ih p _ h; cases le_nat e; exact ⟨_, .isZero a, Res.le_refl _⟩
  | @glue a b c d t =>
    intro p w h
    cases h with
    | known => exact ⟨_, .cons p.1.2.1 (.known p.2.1.2.1), Res.le_refl _⟩
    | cons _ h =>
      refine ⟨_, .cons p.1.2.1 (.cons p.2.1.2.1 h), ?_⟩
      simp only [Ival.map, cons_cons p.2.1]; exact Res.le_refl _
  | cons _ ih =>
    intro p w h
    cases h with
    | known h => exact ⟨_, .known h, Res.le_refl _⟩
    | cons h' h =>
      obtain ⟨v, a, e⟩ := ih p.2 _ h; obtain ⟨J, rfl, e⟩ := le_real e
      exact ⟨_, .cons h' a, cons_mono h' e.1, cons_mono h' e.2⟩
  | @low a b c d t h =>
    intro p w h'
    obtain ⟨J, rfl⟩ : ∃ J, w = .real J := by
      cases h' with | fix f h => cases f; cases h <;> exact ⟨_, rfl⟩
    have j := lows_known h' (.inl rfl) J rfl
    refine ⟨_, .tail p.1.2.1 (.known p.2.1.2.1), ?_, ?_⟩ <;> simp only [Ival.map]
    · have := (tail_in a b c).1; grind
    · rw [tail_low p.1.2.1 h]; exact j.2
  | @high a b c d t h =>
    intro p w h'
    obtain ⟨J, rfl⟩ : ∃ J, w = .real J := by
      cases h' with | fix f h => cases f; cases h <;> exact ⟨_, rfl⟩
    have j := highs_known h' (.inl rfl) J rfl
    refine ⟨_, .tail p.1.2.1 (.known p.2.1.2.1), ?_, ?_⟩ <;> simp only [Ival.map]
    · rw [tail_high p.1.2.1 h]; exact j.1
    · have := (tail_in a b d).2; grind
  | inside h1 h2 =>
    intro p w h
    cases h with
    | known => exact ⟨_, .tail p.1.2.1 (.known p.2.1.2.1), Res.le_refl _⟩
    | cons _ h =>
      refine ⟨_, .tail p.1.2.1 (.cons p.2.1.2.1 h), ?_⟩
      simp only [Ival.map, tail_inside p.1.2.1 p.2.1 h1 h2]; exact Res.le_refl _
  | @part a b c d t h1 h2 h3 =>
    intro p w h
    have cd : -1 ≤ c ∧ c < d ∧ d ≤ 1 := by have := p.1; have := p.2.1; grind
    cases h with
    | known => exact ⟨_, .tail p.1.2.1 (.known p.2.1.2.1), Res.le_refl _⟩
    | cons _ h =>
      cases h with
      | tail _ h =>
        refine ⟨_, .tail p.1.2.1 (.cons p.2.1.2.1 h), ?_⟩
        simp only [Ival.map, tail_part p.1.2.1 cd h1 h2]; exact Res.le_refl _
  | tail _ ih =>
    intro p w h
    cases h with
    | tail h' h =>
      obtain ⟨v, a, e⟩ := ih p.2 _ h; obtain ⟨J, rfl, e⟩ := le_real e
      exact ⟨_, .tail h' a, tail_mono h' e.1, tail_mono h' e.2⟩
  | left h => intro p w h'; cases h'; exact ⟨_, .left (.known p.2.1.2.1) h, Res.le_refl _⟩
  | right h => intro p w h'; cases h'; exact ⟨_, .right (.known p.2.1.2.1) h, Res.le_refl _⟩
  | rtest _ ih =>
    intro p w h
    cases h with
    | left h o => obtain ⟨v, a, e⟩ := ih p.2 _ h; obtain ⟨J, rfl, e⟩ := le_real e; exact ⟨_, .left a (by grind), Res.le_refl _⟩
    | right h o => obtain ⟨v, a, e⟩ := ih p.2 _ h; obtain ⟨J, rfl, e⟩ := le_real e; exact ⟨_, .right a (by grind), Res.le_refl _⟩

theorem Res.le_trans {u v w : Res K} (h : u.Le v) (h' : v.Le w) : u.Le w := by
  cases w with
  | nat => cases le_nat h'; exact h
  | bool => cases le_bool h'; exact h
  | fn => cases le_fn h'; exact h
  | real => obtain ⟨J, rfl, e⟩ := le_real h'; obtain ⟨I, rfl, e'⟩ := le_real h; exact ⟨by grind, by grind⟩
theorem bigs_back {t t' : Term K} (h : Steps t t') : Plain 0 t → ∀ w, Big t' w → ∃ w', Big t w' ∧ w'.Le w := by
  induction h with
  | refl => exact fun _ w h => ⟨w, h, w.le_refl⟩
  | step s _ ih =>
    intro p w h
    obtain ⟨v, a, e⟩ := ih (step_plain s p) w h
    obtain ⟨u, a, e'⟩ := big_back s p v a
    exact ⟨u, a, Res.le_trans e' e⟩

/-! ### What gets known LRT reaches -/

/-- What LRT reaches for w: the value; or a cons whose interval is in w, or sticks out by less than any ε. The ε is needed for cons L (cons L (...)),
which comes to -1 only in the limit. -/
def Reach (t : Term K) : Res K → Prop
  | .nat n => Steps t (.nat n)
  | .bool b => Steps t (.bool b)
  | .fn b => Steps t (.lam b)
  | .real J => ∀ ε, 0 < ε → ∃ a b t', Steps t (.cons a b t') ∧ J.lo - ε ≤ a ∧ b ≤ J.hi + ε

theorem reach_after {t t' : Term K} (h : Steps t t') : ∀ {w}, Reach t' w → Reach t w
  | .nat _, r => h.trans r
  | .bool _, r => h.trans r
  | .fn _, r => h.trans r
  | .real _, r => fun ε e => by obtain ⟨a, b, u, s, o⟩ := r ε e; exact ⟨a, b, u, h.trans s, o⟩

theorem half_zero : (half 0 : K) = 1 := by
  have : (2 : K) ^ 0 = 1 := Semiring.pow_zero _
  unfold half; rw [this]; grind
theorem lows_reach : ∀ n, Steps (lows : Term K) (.cons (-1) (-1 + half n) lows)
  | 0 => by
    have : (-1 : K) + half 0 = 0 := by rw [half_zero]; grind
    rw [this]; exact .step .fix (.one .beta)
  | n + 1 => by
    refine (lows_reach n).trans (.step (.cons .fix) (.step (.cons .beta) ?_))
    have h := half_succ (K := K) n
    have e1 : consOf (-1) (-1 + half n) (-1 : K) = -1 := by rw [cons_plain (by grind) (by grind)]; grind
    have e2 : consOf (-1) (-1 + half n) (0 : K) = -1 + half (n + 1) := by rw [cons_plain (by grind) (by grind)]; grind
    have g : Step (.cons (-1) (-1 + half n) (.cons (-1) 0 lows)) (.cons (-1) (-1 + half (n + 1)) (lows : Term K)) := by
      have := Step.glue (a := (-1 : K)) (b := -1 + half n) (c := -1) (d := 0) (t := lows)
      rwa [e1, e2] at this
    exact .one g
theorem highs_reach : ∀ n, Steps (highs : Term K) (.cons (1 - half n) 1 highs)
  | 0 => by
    have : (1 : K) - half 0 = 0 := by rw [half_zero]; grind
    rw [this]; exact .step .fix (.one .beta)
  | n + 1 => by
    refine (highs_reach n).trans (.step (.cons .fix) (.step (.cons .beta) ?_))
    have h := half_succ (K := K) n
    have e1 : consOf (1 - half n) 1 (1 : K) = 1 := by rw [cons_plain (by grind) (by grind)]; grind
    have e2 : consOf (1 - half n) 1 (0 : K) = 1 - half (n + 1) := by rw [cons_plain (by grind) (by grind)]; grind
    have g : Step (.cons (1 - half n) 1 (.cons 0 1 highs)) (.cons (1 - half (n + 1)) 1 (highs : Term K)) := by
      have := Step.glue (a := 1 - half n) (b := (1 : K)) (c := 0) (d := 1) (t := highs)
      rwa [e1, e2] at this
    exact .one g

/-- 2^-n becomes as small as one likes, as in the rational and in the real numbers. -/
def Within (K : Type) [Field K] [LE K] [LT K] : Prop := ∀ ε : K, 0 < ε → ∃ n, (half n : K) ≤ ε

/-- A tail of a cons comes to a cons whose interval is right up to ε. -/
theorem tail_reach (hs : Within K) {a b c d : K} {t : Term K} (hab : a < b) (hcd : c ≤ d) {ε : K} (e : 0 < ε) :
    ∃ x y t', Steps (.tail a b (.cons c d t)) (.cons x y t') ∧ tailOf a b c - ε ≤ x ∧ y ≤ tailOf a b d + ε := by
  obtain ⟨n, hn⟩ := hs ε e
  by_cases h1 : d ≤ a
  · refine ⟨_, _, _, .step (.low h1) (lows_reach n), ?_, ?_⟩
    · have := tail_low hab (show c ≤ a by grind); grind
    · have := (tail_in a b d).1; grind
  · by_cases h2 : b ≤ c
    · refine ⟨_, _, _, .step (.high h2) (highs_reach n), ?_, ?_⟩
      · have := (tail_in a b c).2; grind
      · have := tail_high hab (show b ≤ d by grind); grind
    · by_cases h3 : a ≤ c ∧ d ≤ b
      · exact ⟨_, _, _, .one (.inside h3.1 h3.2), by grind, by grind⟩
      · exact ⟨_, _, _, .one (.part (by grind) (by grind) (by grind)), by grind, by grind⟩

theorem cons_move {a b x y δ : K} (h : -1 ≤ a ∧ a ≤ b ∧ b ≤ 1) (d : 0 ≤ δ) (e : x ≤ y + δ) : consOf a b x ≤ consOf a b y + δ := by
  have c : cut x - cut y ≤ δ := by
    by_cases o : x ≤ y
    · have := cut_mono o; grind
    · have := cut_near (show y ≤ x by grind); grind
  have := mul_mono (a := b - a) (x := cut x - cut y) (y := δ) (by grind) c
  have := OrderedRing.mul_nonneg (show 0 ≤ 2 - (b - a) by grind) d
  simp only [consOf]; grind
theorem tail_move {a b x y δ ε : K} (h : a < b) (d : 0 ≤ δ) (s : 2 * δ ≤ (b - a) * ε) (e : x ≤ y + δ) : tailOf a b x ≤ tailOf a b y + ε := by
  by_cases o : x ≤ y
  · have := tail_mono h o
    have : 0 ≤ ε := by
      by_cases n : 0 ≤ ε
      · exact n
      · have := OrderedRing.mul_pos (show 0 < b - a by grind) (show 0 < -ε by grind); grind
    grind
  · have n := cut_near (div_mono (a := b - a) (x := 2 * y - a - b) (y := 2 * x - a - b) (by grind) (by grind))
    have k : (2 * x - a - b) / (b - a) - (2 * y - a - b) / (b - a) ≤ ε := by
      have ne : b - a ≠ 0 := by grind
      have := div_mono (a := b - a) (x := 2 * (x - y)) (y := (b - a) * ε) (by grind) (by grind)
      have : (b - a) * ε / (b - a) = ε := by grind
      have : (2 * x - a - b) / (b - a) - (2 * y - a - b) / (b - a) = 2 * (x - y) / (b - a) := by grind
      grind
    simp only [tailOf]; grind

theorem big_reach (hs : Within K) {t : Term K} {w} (h : Big t w) : Plain 0 t → Reach t w := by
  induction h with
  | nat => intro _; exact Steps.refl
  | bool => intro _; exact Steps.refl
  | lam => intro _; exact Steps.refl
  | @app t u b w _ _ ih ih' =>
    intro p
    have f := ih p.1
    exact reach_after ((Steps.lift (f := fun t => .app t u) .app f).trans (.one .beta)) (ih' (put_plain p.2 (steps_plain f p.1)))
  | @fix t b w _ _ ih ih' =>
    intro p
    have f := ih p
    exact reach_after (.step .fix ((Steps.lift (f := fun u => .app u (.fix t)) .app f).trans (.one .beta))) (ih' (put_plain p (steps_plain f p)))
  | @iteTrue c t u w _ _ ih ih' =>
    intro p; exact reach_after ((Steps.lift (f := fun c => .ite c t u) .ite (ih p.1)).trans (.one .iteTrue)) (ih' p.2.1)
  | @iteFalse c t u w _ _ ih ih' =>
    intro p; exact reach_after ((Steps.lift (f := fun c => .ite c t u) .ite (ih p.1)).trans (.one .iteFalse)) (ih' p.2.2)
  | succ _ ih => intro p; exact (Steps.lift .succ (ih p)).trans (.one .succNat)
  | pred _ ih => intro p; exact (Steps.lift .pred (ih p)).trans (.one .predNat)
  | isZero _ ih => intro p; exact (Steps.lift .isZero (ih p)).trans (.one .zeroNat)
  | @left l r t J _ o ih =>
    intro p
    obtain ⟨a, b, t', s, _, h⟩ := ih p.2 ((r - J.hi) / 2) (by grind)
    exact (Steps.lift (f := .rtest l r) .rtest s).trans (.one (.left (by grind)))
  | @right l r t J _ o ih =>
    intro p
    obtain ⟨a, b, t', s, h, _⟩ := ih p.2 ((J.lo - l) / 2) (by grind)
    exact (Steps.lift (f := .rtest l r) .rtest s).trans (.one (.right (by grind)))
  | known _ => intro _ ε e; exact ⟨_, _, _, .refl, by grind, by grind⟩
  | @cons a b t J hab _ ih =>
    intro p ε e
    obtain ⟨c, d, t', s, h, h'⟩ := ih p.2 ε e
    refine ⟨_, _, _, (Steps.lift (f := .cons a b) .cons s).trans (.one .glue), ?_, ?_⟩ <;> simp only [Ival.map]
    · have := cons_move (x := J.lo) (y := c) p.1 (show 0 ≤ ε by grind) (by grind); grind
    · exact cons_move p.1 (show 0 ≤ ε by grind) (by grind)
  | @tail a b t J hab _ ih =>
    intro p ε e
    have pos := OrderedRing.mul_pos (show 0 < b - a by grind) (show 0 < ε / 2 by grind)
    obtain ⟨c, d, t', s, h, h'⟩ := ih p.2 ((b - a) * (ε / 2) / 2) (by grind)
    have q := (steps_plain s p.2).1
    obtain ⟨x, y, u, s', o, o'⟩ := tail_reach hs (t := t') hab q.2.1 (show 0 < ε / 2 by grind)
    refine ⟨x, y, u, (Steps.lift (f := .tail a b) .tail s).trans s', ?_, ?_⟩ <;> simp only [Ival.map]
    · have := tail_move (x := J.lo) (y := c) (ε := ε / 2) hab (show 0 ≤ (b - a) * (ε / 2) / 2 by grind) (by grind) (by grind); grind
    · have := tail_move (x := d) (y := J.hi) (ε := ε / 2) hab (show 0 ≤ (b - a) * (ε / 2) / 2 by grind) (by grind) (by grind); grind

/-! ### Environments -/

/-- What the variables of an environment stand for, as programs without free variables. -/
def vals : Env K → Nat → Term K
  | .nil => .var
  | .name t ρ rest => push (inst (vals ρ) 0 t) (vals rest)
  | .one t ρ _ rest => push (inst (vals ρ) 0 t) (vals rest)
/-- The program t in ρ. -/
def close (ρ : Env K) (t : Term K) : Term K := inst (vals ρ) 0 t

/-- ρ has n variables, each of which stands for a program of LRT: there is no `let`. -/
def Good : Env K → Nat → Prop
  | .nil, n => n = 0
  | .name t ρ rest, n => (∃ m, Good ρ m ∧ Plain m t) ∧ ∃ k, n = k + 1 ∧ Good rest k
  | .one _ _ _ _, _ => False

theorem vals_plain : ∀ {ρ : Env K} {n}, Good ρ n → ∀ i, i < n → Plain 0 (vals ρ i)
  | .nil, _, h, i, l => by cases h; omega
  | .name t ρ rest, _, ⟨⟨m, g, p⟩, k, e, g'⟩, i, l => by
    subst e
    cases i with
    | zero => exact inst_plain (vals_plain g) (by rwa [Nat.zero_add])
    | succ i => exact vals_plain g' i (by omega)

theorem get_good {ρ : Env K} {p i p' ρ' t'} (h : ρ.get p i p' ρ' t') : ∀ {n}, Good ρ n →
    p' = 0 :: p ∧ (∃ m, Good ρ' m ∧ Plain m t') ∧ vals ρ i = close ρ' t' := by
  induction h with
  | name => intro n g; exact ⟨rfl, g.1, rfl⟩
  | one => intro n g; exact g.elim
  | nextName _ ih => intro n g; obtain ⟨_, k, _, g⟩ := g; exact ih g
  | nextOne => intro n g; exact g.elim

theorem close_push {ρ ρ' : Env K} {u b : Term K} {m} (g : Good ρ' m) (p : Plain (m + 1) b) :
    put (close ρ u) (inst (vals ρ') 1 b) = close (.name u ρ ρ') b :=
  inst_put (k := 0) (vals_plain g) (by rwa [Nat.zero_add])

def Value.res : Value K → Res K
  | .nat n => .nat n
  | .bool b => .bool b
  | .fn t ρ => .fn (inst (vals ρ) 1 t)
def Value.Good : Value K → Prop
  | .fn t ρ => ∃ m, Lrt.Good ρ m ∧ Plain (m + 1) t
  | _ => True

variable {L : Prop} {D : Decided K}

mutual
theorem goes_big {p ρ t p' ρ' t' n} (g : Good ρ n) (pl : Plain n t) : Goes L D p ρ t p' ρ' t' →
    (∃ m, Good ρ' m ∧ Plain m t') ∧ ∀ w, Big (close ρ' t') w → Big (close ρ t) w
  | .var h => by
    obtain ⟨_, m, e⟩ := get_good h g
    refine ⟨m, fun w b => ?_⟩
    simp only [close, inst, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    rwa [e]
  | .app h => by
    obtain ⟨⟨m, g', p'⟩, a⟩ := shows_big g pl.1 h
    exact ⟨⟨m + 1, ⟨⟨n, g, pl.2⟩, m, rfl, g'⟩, p'⟩, fun w b => .app a (by rw [← close_push g' p'] at b; exact b)⟩
  | .fix (t := t) h => by
    obtain ⟨⟨m, g', p'⟩, a⟩ := shows_big g (t := t) pl h
    exact ⟨⟨m + 1, ⟨⟨n, g, pl⟩, m, rfl, g'⟩, p'⟩, fun w b => .fix a (by rw [← close_push g' p'] at b; exact b)⟩
  | .iteTrue h => ⟨⟨n, g, pl.2.1⟩, fun _ b => .iteTrue (shows_big g pl.1 h).2 b⟩
  | .iteFalse h => ⟨⟨n, g, pl.2.2⟩, fun _ b => .iteFalse (shows_big g pl.1 h).2 b⟩
  | .share => pl.elim
theorem shows_big {p ρ t w n} (g : Good ρ n) (pl : Plain n t) : Shows L D p ρ t w → w.Good ∧ Big (close ρ t) w.res
  | .head h a => by
    obtain ⟨⟨m, g', p'⟩, f⟩ := goes_big g pl h
    have := shows_big g' p' a
    exact ⟨this.1, f _ this.2⟩
  | .lam => ⟨⟨n, g, pl⟩, .lam⟩
  | .nat => ⟨trivial, .nat⟩
  | .bool => ⟨trivial, .bool⟩
  | .succ (t := t) a => ⟨trivial, .succ (shows_big g (t := t) pl a).2⟩
  | .pred (t := t) a => ⟨trivial, .pred (shows_big g (t := t) pl a).2⟩
  | .isZero (t := t) a => ⟨trivial, .isZero (shows_big g (t := t) pl a).2⟩
  | .left a h _ => ⟨trivial, .left (known_big g pl.2 a) h⟩
  | .right a h _ => ⟨trivial, .right (known_big g pl.2 a) h⟩
theorem known_big {p ρ t n} {J : Ival K} (g : Good ρ n) (pl : Plain n t) : Known L D p ρ t J → Big (close ρ t) (.real J)
  | .head h a => by
    obtain ⟨⟨m, g', p'⟩, f⟩ := goes_big g pl h
    exact f _ (known_big g' p' a)
  | .rat => pl.elim
  | .known h => .known h
  | .cons h a => .cons h (known_big g pl.2 a)
  | .tail h a => .tail h (known_big g pl.2 a)
  | .op _ _ _ => pl.elim
  | .limit _ _ => pl.elim
end

/-- Every answer is allowed. -/
def Any : Decided K := fun _ _ _ _ => True

/-- A variable that stands for a variable, and so on, comes to a program that is none. -/
theorem resolve : ∀ (ρ : Env K) {n t} (p : Addr), Good ρ n → Plain n t → ∃ p' ρ' t' m, (∀ i, t' ≠ .var i) ∧ Good ρ' m ∧ Plain m t' ∧
    close ρ' t' = close ρ t ∧ (∀ w, Shows L Any p' ρ' t' w → Shows L Any p ρ t w) ∧ (∀ J, Known L Any p' ρ' t' J → Known L Any p ρ t J) := by
  intro ρ
  have base : ∀ {ρ : Env K} {n t} (p : Addr), Good ρ n → Plain n t → (∀ i, t ≠ .var i) → ∃ p' ρ' t' m, (∀ i, t' ≠ .var i) ∧ Good ρ' m ∧
      Plain m t' ∧ close ρ' t' = close ρ t ∧ (∀ w, Shows L Any p' ρ' t' w → Shows L Any p ρ t w) ∧
      (∀ J, Known L Any p' ρ' t' J → Known L Any p ρ t J) :=
    fun p g pl v => ⟨p, _, _, _, v, g, pl, rfl, fun _ h => h, fun _ h => h⟩
  induction ρ with
  | nil =>
    intro n t p g pl
    refine base p g pl fun i e => ?_
    subst e; cases g; exact absurd pl (Nat.not_lt_zero _)
  | one => intro n t p g; exact g.elim
  | name t0 ρ0 rest ih0 ih =>
    intro n t p g pl
    by_cases v : ∀ i, t ≠ .var i
    · exact base p g pl v
    · obtain ⟨i, rfl⟩ : ∃ i, t = .var i := by
        apply Classical.byContradiction; intro h; exact v fun i e => h ⟨i, e⟩
      obtain ⟨⟨m, g0, p0⟩, k, rfl, g'⟩ := g
      cases i with
      | zero =>
        obtain ⟨p', ρ', t', m', nv, a, b, c, d, e⟩ := ih0 (0 :: p) g0 p0
        exact ⟨p', ρ', t', m', nv, a, b, c, fun w h => .head (.var .name) (d w h), fun J h => .head (.var .name) (e J h)⟩
      | succ i =>
        obtain ⟨p', ρ', t', m', nv, a, b, c, d, e⟩ := ih (t := .var i) p g' (show i < k by simp only [Plain] at pl; omega)
        refine ⟨p', ρ', t', m', nv, a, b, c, fun w h => ?_, fun J h => ?_⟩
        · have := d w h
          generalize hx : (Term.var i : Term K) = x at this
          cases this <;> cases hx
          rename_i a h; cases h with | var h => exact .head (.var (.nextName h)) a
        · have := e J h
          generalize hx : (Term.var i : Term K) = x at this
          cases this <;> cases hx
          rename_i a h; cases h with | var h => exact .head (.var (.nextName h)) a

/-- w is found by the run with addresses. -/
def Found (L : Prop) (p : Addr) (ρ : Env K) (t : Term K) : Res K → Prop
  | .nat n => Shows L Any p ρ t (.nat n)
  | .bool b => Shows L Any p ρ t (.bool b)
  | .fn b => ∃ b' ρ', Shows L Any p ρ t (.fn b' ρ') ∧ inst (vals ρ') 1 b' = b
  | .real J => Known L Any p ρ t J

theorem found_after {p ρ t p' ρ' t'} (h1 : ∀ w, Shows L Any p' ρ' t' w → Shows L Any p ρ t w)
    (h2 : ∀ J : Ival K, Known L Any p' ρ' t' J → Known L Any p ρ t J) : ∀ {w}, Found L p' ρ' t' w → Found L p ρ t w
  | .nat _, h => h1 _ h
  | .bool _, h => h1 _ h
  | .fn _, ⟨b, ρ, h, e⟩ => ⟨b, ρ, h1 _ h, e⟩
  | .real _, h => h2 _ h
theorem found_head {p ρ t p' ρ' t'} (h : Goes L Any p ρ t p' ρ' t') {w : Res K} (f : Found L p' ρ' t' w) : Found L p ρ t w :=
  found_after (fun _ => .head h) (fun _ => .head h) f

theorem big_found {T : Term K} {w} (h : Big T w) : ∀ {ρ t n} (p : Addr), Good ρ n → Plain n t → close ρ t = T → Found L p ρ t w := by
  induction h with
  | nat =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, _, _, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first | exact absurd rfl (nv _) | (cases e; exact Shows.nat)
  | bool =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, _, _, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first | exact absurd rfl (nv _) | (cases e; exact Shows.bool)
  | lam =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, _, _, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first | exact absurd rfl (nv _) | (cases e; exact ⟨_, _, .lam, rfl⟩)
  | app _ _ ih ih' =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e
         obtain ⟨b', ρb, s, eb⟩ := ih (0 :: p') g pl.1 rfl
         obtain ⟨⟨mb, gb, pb⟩, _⟩ := shows_big g pl.1 s
         refine found_head (.app s) (ih' _ (n := mb + 1) ⟨⟨m, g, pl.2⟩, mb, rfl, gb⟩ pb ?_)
         rw [← close_push gb pb, eb]; rfl)
  | fix _ _ ih ih' =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (rename_i t'
         cases e
         obtain ⟨b', ρb, s, eb⟩ := ih (t := t') (0 :: p') g pl rfl
         obtain ⟨⟨mb, gb, pb⟩, _⟩ := shows_big (t := t') g pl s
         refine found_head (.fix s) (ih' _ (n := mb + 1) ⟨⟨m, g, pl⟩, mb, rfl, gb⟩ pb ?_)
         rw [← close_push gb pb, eb]; rfl)
  | iteTrue _ _ ih ih' =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact found_head (.iteTrue (ih (0 :: p') g pl.1 rfl)) (ih' _ g pl.2.1 rfl))
  | iteFalse _ _ ih ih' =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact found_head (.iteFalse (ih (0 :: p') g pl.1 rfl)) (ih' _ g pl.2.2 rfl))
  | succ _ ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (rename_i t'; cases e; exact Shows.succ (ih (t := t') (0 :: p') g pl rfl))
  | pred _ ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (rename_i t'; cases e; exact Shows.pred (ih (t := t') (0 :: p') g pl rfl))
  | isZero _ ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (rename_i t'; cases e; exact Shows.isZero (ih (t := t') (0 :: p') g pl rfl))
  | left _ o ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact Shows.left (ih (0 :: p') g pl.2 rfl) o trivial)
  | right _ o ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact Shows.right (ih (0 :: p') g pl.2 rfl) o trivial)
  | known o =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact Known.known o)
  | cons o _ ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact Known.cons o (ih (0 :: p') g pl.2 rfl))
  | tail o _ ih =>
    intro ρ t n p g pl e
    obtain ⟨p', ρ', t', m, nv, g, pl, c, d, k⟩ := resolve (L := L) ρ p g pl
    refine found_after d k ?_
    rw [← c] at e
    cases t' <;> simp only [close, inst, reduceCtorEq] at e <;> first
      | exact absurd rfl (nv _)
      | (cases e; exact Known.tail o (ih (0 :: p') g pl.2 rfl))

/-! ### Choices that are remembered -/

/-- σ' answers as σ below the address p. -/
def Agree (p : Addr) (σ' σ : Choice K) : Prop := ∀ q ρ t, p <:+ q → σ' q ρ t = σ q ρ t

open Classical in
/-- σ below the address 0 :: p, and elsewhere σ'. -/
noncomputable def mix (p : Addr) (σ σ' : Choice K) : Choice K := fun q ρ t => if (0 :: p) <:+ q then σ q ρ t else σ' q ρ t

theorem mix_first {p : Addr} {τ σ σ' : Choice K} (h : Agree p τ (mix p σ σ')) : Agree (0 :: p) τ σ := by
  intro q ρ t s
  rw [h q ρ t ((List.suffix_cons 0 p).trans s)]; simp only [mix, s, ite_true]
theorem apart {k : Nat} {p q : Addr} (hk : k ≠ 0) (h : (k :: p) <:+ q) : ¬(0 :: p) <:+ q := by
  intro h'
  have := (List.suffix_or_suffix_of_suffix h h').elim (fun s => s.eq_of_length (by simp)) (fun s => (s.eq_of_length (by simp)).symm)
  cases this; exact hk rfl
theorem mix_second {p : Addr} {k} (hk : k ≠ 0) {τ σ σ' : Choice K} (h : Agree p τ (mix p σ σ')) : Agree (k :: p) τ σ' := by
  intro q ρ t s
  rw [h q ρ t ((List.suffix_cons k p).trans s)]; simp only [mix, apart hk s, ite_false]
theorem mix_here {p : Addr} {τ σ σ' : Choice K} (h : Agree p τ (mix p σ σ')) (ρ : Env K) (t : Term K) : τ p ρ t = σ' p ρ t := by
  rw [h p ρ t (List.suffix_refl p)]
  have : ¬(0 :: p) <:+ p := fun s => by have := s.length_le; simp only [List.length_cons] at this; omega
  simp only [mix, this, ite_false]

mutual
/-- Without `let` no address is met twice in a run, so its answers can be remembered by address. -/
theorem goes_mem {p ρ t p' ρ' t' n} (g : Good ρ n) (pl : Plain n t) : Goes L Any p ρ t p' ρ' t' →
    ∃ k, p' = k :: p ∧ ∃ σ : Choice K, ∀ τ, (k ≠ 0 → Agree (0 :: p) τ σ) → Goes L (byChoice τ) p ρ t p' ρ' t'
  | .var h => ⟨0, (get_good h g).1, fun _ _ _ => true, fun _ _ => .var h⟩
  | .app h => by obtain ⟨σ, f⟩ := shows_mem g pl.1 h; exact ⟨1, rfl, σ, fun τ a => .app (f τ (a (by omega)))⟩
  | .fix (t := t) h => by obtain ⟨σ, f⟩ := shows_mem g (t := t) pl h; exact ⟨1, rfl, σ, fun τ a => .fix (f τ (a (by omega)))⟩
  | .iteTrue h => by obtain ⟨σ, f⟩ := shows_mem g pl.1 h; exact ⟨1, rfl, σ, fun τ a => .iteTrue (f τ (a (by omega)))⟩
  | .iteFalse h => by obtain ⟨σ, f⟩ := shows_mem g pl.1 h; exact ⟨2, rfl, σ, fun τ a => .iteFalse (f τ (a (by omega)))⟩
  | .share => pl.elim
theorem shows_mem {p ρ t w n} (g : Good ρ n) (pl : Plain n t) : Shows L Any p ρ t w →
    ∃ σ : Choice K, ∀ τ, Agree p τ σ → Shows L (byChoice τ) p ρ t w
  | .head h a => by
    obtain ⟨m, g', p'⟩ := (goes_big g pl h).1
    obtain ⟨k, e, σ, f⟩ := goes_mem g pl h
    obtain ⟨σ', f'⟩ := shows_mem g' p' a
    subst e
    by_cases hk : k = 0
    · subst hk
      exact ⟨σ', fun τ a => .head (f τ (fun h => (h rfl).elim)) (f' τ fun q ρ t s => a q ρ t ((List.suffix_cons 0 p).trans s))⟩
    · exact ⟨mix p σ σ', fun τ a => .head (f τ fun _ => mix_first a) (f' τ (mix_second hk a))⟩
  | .lam => ⟨fun _ _ _ => true, fun _ _ => .lam⟩
  | .nat => ⟨fun _ _ _ => true, fun _ _ => .nat⟩
  | .bool => ⟨fun _ _ _ => true, fun _ _ => .bool⟩
  | .succ (t := t) a => by
    obtain ⟨σ, f⟩ := shows_mem g (t := t) pl a
    exact ⟨mix p σ σ, fun τ a => .succ (f τ (mix_first a))⟩
  | .pred (t := t) a => by
    obtain ⟨σ, f⟩ := shows_mem g (t := t) pl a
    exact ⟨mix p σ σ, fun τ a => .pred (f τ (mix_first a))⟩
  | .isZero (t := t) a => by
    obtain ⟨σ, f⟩ := shows_mem g (t := t) pl a
    exact ⟨mix p σ σ, fun τ a => .isZero (f τ (mix_first a))⟩
  | .left a h _ => by
    obtain ⟨σ, f⟩ := known_mem g pl.2 a
    exact ⟨mix p σ fun _ _ _ => true, fun τ a => .left (f τ (mix_first a)) h (mix_here a _ _)⟩
  | .right a h _ => by
    obtain ⟨σ, f⟩ := known_mem g pl.2 a
    exact ⟨mix p σ fun _ _ _ => false, fun τ a => .right (f τ (mix_first a)) h (mix_here a _ _)⟩
theorem known_mem {p ρ t n} {J : Ival K} (g : Good ρ n) (pl : Plain n t) : Known L Any p ρ t J →
    ∃ σ : Choice K, ∀ τ, Agree p τ σ → Known L (byChoice τ) p ρ t J
  | .head h a => by
    obtain ⟨m, g', p'⟩ := (goes_big g pl h).1
    obtain ⟨k, e, σ, f⟩ := goes_mem g pl h
    obtain ⟨σ', f'⟩ := known_mem g' p' a
    subst e
    by_cases hk : k = 0
    · subst hk
      exact ⟨σ', fun τ a => .head (f τ (fun h => (h rfl).elim)) (f' τ fun q ρ t s => a q ρ t ((List.suffix_cons 0 p).trans s))⟩
    · exact ⟨mix p σ σ', fun τ a => .head (f τ fun _ => mix_first a) (f' τ (mix_second hk a))⟩
  | .rat => pl.elim
  | .known h => ⟨fun _ _ _ => true, fun _ _ => .known h⟩
  | .cons h a => by obtain ⟨σ, f⟩ := known_mem g pl.2 a; exact ⟨mix p σ σ, fun τ a => .cons h (f τ (mix_first a))⟩
  | .tail h a => by obtain ⟨σ, f⟩ := known_mem g pl.2 a; exact ⟨mix p σ σ, fun τ a => .tail h (f τ (mix_first a))⟩
  | .op _ _ _ => pl.elim
  | .limit _ _ => pl.elim
end

/-! ### Conservativity -/

theorem good_nil : Good (.nil : Env K) 0 := rfl
theorem close_nil {t : Term K} (h : Plain 0 t) : close .nil t = t := inst_id h
theorem big_known {t : Term K} (h : Plain 0 t) {J} (b : Big t (.real J)) : ∃ σ, Known L (byChoice σ) [] .nil t J := by
  obtain ⟨σ, f⟩ := known_mem good_nil h (big_found (L := L) b (ρ := .nil) [] good_nil h (close_nil h))
  exact ⟨σ, f σ fun _ _ _ _ => rfl⟩

/-- **LRT reaches a truth value if and only if the amended language gives it**, for some answers of the tests. -/
theorem same_bool (hs : Within K) {t : Term K} (h : Plain 0 t) (b : Bool) :
    Steps t (.bool b) ↔ ∃ σ, Eval L σ [] .nil t (.bool b) := by
  constructor
  · intro s
    obtain ⟨w, a, e⟩ := bigs_back s h _ .bool
    cases le_bool e
    obtain ⟨σ, f⟩ := shows_mem good_nil h (big_found (L := L) a (ρ := .nil) [] good_nil h (close_nil h))
    exact ⟨σ, shows_eval (f σ fun _ _ _ _ => rfl)⟩
  · rintro ⟨σ, a⟩
    have := (shows_big good_nil h (eval_shows a)).2
    rw [close_nil h] at this; exact big_reach hs this h
/-- And the same for natural numbers. -/
theorem same_nat (hs : Within K) {t : Term K} (h : Plain 0 t) (n : Nat) :
    Steps t (.nat n) ↔ ∃ σ, Eval L σ [] .nil t (.nat n) := by
  constructor
  · intro s
    obtain ⟨w, a, e⟩ := bigs_back s h _ .nat
    cases le_nat e
    obtain ⟨σ, f⟩ := shows_mem good_nil h (big_found (L := L) a (ρ := .nil) [] good_nil h (close_nil h))
    exact ⟨σ, shows_eval (f σ fun _ _ _ _ => rfl)⟩
  · rintro ⟨σ, a⟩
    have := (shows_big good_nil h (eval_shows a)).2
    rw [close_nil h] at this; exact big_reach hs this h

/-- **What LRT finds out about a real number, the amended language answers too**: if t comes to cons [a, b] t', there is an answer in [a, b]. -/
theorem reached {t t' : Term K} (h : Plain 0 t) {a b} (s : Steps t (.cons a b t')) :
    ∃ σ J, Ask L σ (b - a) [] .nil t J ∧ a ≤ J.lo ∧ J.hi ≤ b := by
  obtain ⟨w, x, e⟩ := bigs_back s h _ (.known (steps_plain s h).1.2.1)
  obtain ⟨J, rfl, e⟩ := le_real e
  obtain ⟨σ, k⟩ := big_known (L := L) h x
  exact ⟨σ, J, ask_iff.2 ⟨k, by grind⟩, e⟩
/-- **And no answer says more than LRT does**, up to any δ: t comes to a cons whose interval is in the answer, but for δ. -/
theorem answered (hs : Within K) {t : Term K} (h : Plain 0 t) {σ ε J} (a : Ask L σ ε [] .nil t J) {δ : K} (d : 0 < δ) :
    ∃ x y t', Steps t (.cons x y t') ∧ J.lo - δ ≤ x ∧ y ≤ J.hi + δ := by
  have := known_big good_nil h (ask_known a)
  rw [close_nil h] at this
  exact big_reach hs this h δ d

/-- Why there is a δ: tail [0, 1] (cons [-1, 0] t) is answered with [-1, -1] at once, where LRT goes on with cons L (cons L (...)). -/
theorem point {σ : Choice K} (t : Term K) : Ask L σ 0 [] .nil (.tail 0 1 (.cons (-1) 0 t)) ⟨-1, -1⟩ := by
  have e1 : tailOf (0 : K) 1 (-1) = -1 := tail_low (by grind) (by grind)
  have e2 : tailOf (0 : K) 1 0 = -1 := tail_low (by grind) (by grind)
  have := Ask.tail (L := L) (σ := σ) (ε := 0) (δ := 1) (p := []) (ρ := .nil) (a := (0 : K)) (b := 1) (t := .cons (-1) 0 t) (J := ⟨-1, 0⟩)
    (by grind) (.known (by grind) (by grind)) (by simp only [e1, e2]; grind)
  simp only [Ival.map, e1, e2] at this; exact this
end
end Edoxa.Lrt
