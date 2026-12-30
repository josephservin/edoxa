/-
LRT, the language for real numbers of J. R. Marcial-Romero and M. H. Escardo (2007), as PLAN.md amends it ("LRT as the language of real
numbers"): with operations as constants, numbers that are asked for only as exactly as they are needed, `let`, and `limit`.

A program runs in an environment, and at an *address*, the path to it through the evaluation. The answers of the tests are a function
σ of the address (and of the test itself and its environment): what is remembered of them. A variable of a `lam` is computed anew, at a new address, wherever it is used, so its
tests may answer otherwise each time: this is the call by name of LRT. A variable of a `let` always has the address of its `let`: one number.

`Ask ε p ρ t J`: asked for within ε, the program t answers with the interval J (M ⇓ₙ J of PLAN.md, for ε = 2^-n). The answers are not
unique: a rule may ask for its parts more exactly than it has to.

* `ask_width`     an answer is no wider than ε
* `ask_sound`     **soundness**: if numbers can be given to a program and its parts so that the constructs mean what they should
                  (`Valued`), each answer holds the number of its program
* `test_left`, `test_right`   and each answer of a test is a right one
* `eval_unique`   truth values, natural numbers and functions depend on σ only, not on how exactly numbers were asked for
* `common`        **coherence**: any answers of one program, as many as one likes, have a number in common. Here it is not
                  assumed that the program has a number; but it is without `limit`, for which the programmer answers
* `one_number`    if K is complete, as the real numbers are, one number is in all of them
* `only_one`      and if there are answers for every ε, no other one is
* `let_same`      `let x = M in x - x` never excludes 0, whatever M does; `name_differs`: with `lam` in place of `let` it may answer 1
* `top_valued`, `top_answers`   a program that calls itself for ever has a number, and an answer for every ε

Assumed is nothing about K but that it is an ordered field. Intervals have their ends in K. Operations are any functions with
any way to enclose them; those of the library are in Ball.lean and the files after it. That a program has an answer
(completeness) is in LrtComplete.lean. Not shown: that the values are those which LRT gives in its powerdomain; and that the library
follows these rules: its rtail asks for a fixed number of bits, which is not enough for completeness (`fixed_bits_fail`). There a test is known by its place in the run of a goal, not by its address, and an interval that is known already may be used in place of a new one.
-/
import EdoxaProofs.Graph
namespace Edoxa.Lrt
open Lean.Grind

/-! ### The language -/

inductive Term (K : Type) where
  | var (i : Nat)
  | lam (t : Term K)
  | app (t u : Term K)
  /-- Y t -/
  | fix (t : Term K)
  | nat (n : Nat)
  | bool (b : Bool)
  | succ (t : Term K)
  | pred (t : Term K)
  | isZero (t : Term K)
  | ite (c t u : Term K)
  | cons (a b : K) (t : Term K)
  | tail (a b : K) (t : Term K)
  | rtest (l r : K) (t : Term K)
  /-- a rational number -/
  | rat (q : K)
  | op (f : K → K → K) (t u : Term K)
  /-- the variable is one number, with its choices -/
  | share (t u : Term K)
  /-- the number x with |t n - x| ≤ 2^-n for all n -/
  | limit (t : Term K)

abbrev Addr := List Nat

/-- What the variables stand for: a program with its own environment, computed where it is used or at a fixed address. -/
inductive Env (K : Type) where
  | nil
  | name (t : Term K) (ρ : Env K) (rest : Env K)
  | one (t : Term K) (ρ : Env K) (p : Addr) (rest : Env K)

/-- `ρ.get p i p' ρ' t`: the variable i, used at p, is the program t in ρ' at the address p'. -/
inductive Env.get {K : Type} : Env K → Addr → Nat → Addr → Env K → Term K → Prop where
  | name {t ρ rest p} : Env.get (.name t ρ rest) p 0 (0 :: p) ρ t
  | one {t ρ q rest p} : Env.get (.one t ρ q rest) p 0 q ρ t
  | nextName {t ρ rest p i p' ρ' t'} : Env.get rest p i p' ρ' t' → Env.get (.name t ρ rest) p (i + 1) p' ρ' t'
  | nextOne {t ρ q rest p i p' ρ' t'} : Env.get rest p i p' ρ' t' → Env.get (.one t ρ q rest) p (i + 1) p' ρ' t'

theorem get_unique {K : Type} {ρ : Env K} {p i p1 ρ1 t1 p2 ρ2 t2} (h : ρ.get p i p1 ρ1 t1) (h' : ρ.get p i p2 ρ2 t2) :
    p1 = p2 ∧ ρ1 = ρ2 ∧ t1 = t2 := by
  induction h with
  | name => cases h'; exact ⟨rfl, rfl, rfl⟩
  | one => cases h'; exact ⟨rfl, rfl, rfl⟩
  | nextName _ ih => cases h' with | nextName h' => exact ih h'
  | nextOne _ ih => cases h' with | nextOne h' => exact ih h'

/-- What the tests answer: `σ p ρ t` is the answer of the test t in the environment ρ at the address p. -/
abbrev Choice (K : Type) := Addr → Env K → Term K → Bool

/-- What is not a number. -/
inductive Value (K : Type) where
  | nat (n : Nat)
  | bool (b : Bool)
  | fn (t : Term K) (ρ : Env K)

structure Ival (K : Type) where
  lo : K
  hi : K

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false

def Ival.Has (J : Ival K) (x : K) : Prop := J.lo ≤ x ∧ x ≤ J.hi
def Ival.map (f : K → K) (J : Ival K) : Ival K := ⟨f J.lo, f J.hi⟩

open Classical in
/-- Cut off at -1 and 1. -/
noncomputable def cut (x : K) : K := if x < -1 then -1 else if 1 < x then 1 else x
/-- `cons`: from [-1, 1] to [a, b]. -/
noncomputable def consOf (a b x : K) : K := ((b - a) * cut x + a + b) / 2
/-- `tail`: back again. -/
noncomputable def tailOf (a b x : K) : K := cut ((2 * x - a - b) / (b - a))
/-- 2^-n. -/
def half (n : Nat) : K := 1 / 2 ^ n

/-! ### The evaluation -/

variable (L : Prop) (σ : Choice K)

mutual
/-- A step that only finds out which program is meant. -/
inductive Head : Addr → Env K → Term K → Addr → Env K → Term K → Prop where
  | var {p ρ i p' ρ' t} : ρ.get p i p' ρ' t → Head p ρ (.var i) p' ρ' t
  | app {p ρ t u b ρ'} : Eval (0 :: p) ρ t (.fn b ρ') → Head p ρ (.app t u) (1 :: p) (.name u ρ ρ') b
  | fix {p ρ t b ρ'} : Eval (0 :: p) ρ t (.fn b ρ') → Head p ρ (.fix t) (1 :: p) (.name (.fix t) ρ ρ') b
  | iteTrue {p ρ c t u} : Eval (0 :: p) ρ c (.bool true) → Head p ρ (.ite c t u) (1 :: p) ρ t
  | iteFalse {p ρ c t u} : Eval (0 :: p) ρ c (.bool false) → Head p ρ (.ite c t u) (2 :: p) ρ u
  | share {p ρ t u} : Head p ρ (.share t u) (1 :: p) (.one t ρ (0 :: p) ρ) u
/-- The value of a program that is no number. -/
inductive Eval : Addr → Env K → Term K → Value K → Prop where
  | head {p ρ t p' ρ' t' w} : Head p ρ t p' ρ' t' → Eval p' ρ' t' w → Eval p ρ t w
  | lam {p ρ t} : Eval p ρ (.lam t) (.fn t ρ)
  | nat {p ρ n} : Eval p ρ (.nat n) (.nat n)
  | bool {p ρ b} : Eval p ρ (.bool b) (.bool b)
  | succ {p ρ t n} : Eval (0 :: p) ρ t (.nat n) → Eval p ρ (.succ t) (.nat (n + 1))
  | pred {p ρ t n} : Eval (0 :: p) ρ t (.nat n) → Eval p ρ (.pred t) (.nat (n - 1))
  | isZero {p ρ t n} : Eval (0 :: p) ρ t (.nat n) → Eval p ρ (.isZero t) (.bool (n == 0))
  /-- true, "left", needs a number below r, and that σ has it so -/
  | left {p ρ l r t ε J} : Ask ε (0 :: p) ρ t J → J.hi < r → σ p ρ (.rtest l r t) = true → Eval p ρ (.rtest l r t) (.bool true)
  | right {p ρ l r t ε J} : Ask ε (0 :: p) ρ t J → l < J.lo → σ p ρ (.rtest l r t) = false → Eval p ρ (.rtest l r t) (.bool false)
/-- The answer of a number that is asked for within ε. -/
inductive Ask : K → Addr → Env K → Term K → Ival K → Prop where
  | head {ε p ρ t p' ρ' t' J} : Head p ρ t p' ρ' t' → Ask ε p' ρ' t' J → Ask ε p ρ t J
  /-- an answer from before that was more exact -/
  | kept {ε δ p ρ t J} : Ask δ p ρ t J → δ ≤ ε → Ask ε p ρ t J
  | rat {ε p ρ q} : 0 ≤ ε → Ask ε p ρ (.rat q) ⟨q, q⟩
  /-- [a, b] is narrow enough: t is not run -/
  | known {ε p ρ a b t} : a ≤ b → b - a ≤ ε → Ask ε p ρ (.cons a b t) ⟨a, b⟩
  /-- what counts is how narrow the image is; `cons_bits` and `tail_bits` say which δ is always small enough -/
  | cons {ε δ p ρ a b t J} : a ≤ b → Ask δ (0 :: p) ρ t J → consOf a b J.hi - consOf a b J.lo ≤ ε → Ask ε p ρ (.cons a b t) (J.map (consOf a b))
  | tail {ε δ p ρ a b t J} : a < b → Ask δ (0 :: p) ρ t J → tailOf a b J.hi - tailOf a b J.lo ≤ ε → Ask ε p ρ (.tail a b t) (J.map (tailOf a b))
  | op {ε δ δ' p ρ f t u I J M} : Ask δ (0 :: p) ρ t I → Ask δ' (1 :: p) ρ u J → (∀ x y, I.Has x → J.Has y → M.Has (f x y)) →
      M.hi - M.lo ≤ ε → Ask ε p ρ (.op f t u) M
  | limit {ε δ p ρ t n J} : L → Ask δ (n :: p) ρ (.app t (.nat n)) J → δ + 2 * half n ≤ ε →
      Ask ε p ρ (.limit t) ⟨J.lo - half n, J.hi + half n⟩
end

/-! ### Some arithmetic -/

theorem cut_mono {x y : K} (h : x ≤ y) : cut x ≤ cut y := by unfold cut; grind
theorem cut_near {x y : K} (h : x ≤ y) : cut y - cut x ≤ y - x := by unfold cut; grind
theorem cut_in (x : K) : -1 ≤ cut x ∧ cut x ≤ 1 := by unfold cut; grind

theorem half_le {x y : K} (h : x ≤ y) : x / 2 ≤ y / 2 := by grind
theorem mul_mono {a x y : K} (ha : 0 ≤ a) (h : x ≤ y) : a * x ≤ a * y := by
  have := OrderedRing.mul_nonneg ha (show 0 ≤ y - x by grind)
  grind
theorem div_mono {a x y : K} (ha : 0 < a) (h : x ≤ y) : x / a ≤ y / a := by
  refine Ball.le_of_mul ha ?_
  have : a ≠ 0 := by grind
  have e : ∀ z : K, z / a * a = z := by intro z; grind
  rw [e, e]; exact h

theorem cons_mono {a b x y : K} (hab : a ≤ b) (h : x ≤ y) : consOf a b x ≤ consOf a b y := by
  have := mul_mono (show 0 ≤ b - a by grind) (cut_mono h)
  unfold consOf; grind
theorem tail_mono {a b x y : K} (hab : a < b) (h : x ≤ y) : tailOf a b x ≤ tailOf a b y :=
  cut_mono (div_mono (by grind) (by grind))
theorem cons_in {a b : K} (hab : a ≤ b) (x : K) : a ≤ consOf a b x ∧ consOf a b x ≤ b := by
  have h := cut_in x
  have := mul_mono (show 0 ≤ b - a by grind) h.1
  have := mul_mono (show 0 ≤ b - a by grind) h.2
  unfold consOf; grind

theorem has_map {f : K → K} (hf : ∀ x y, x ≤ y → f x ≤ f y) {J : Ival K} {x : K} (h : J.Has x) : (J.map f).Has (f x) :=
  ⟨hf _ _ h.1, hf _ _ h.2⟩

/-! ### Soundness -/

/-- V gives each program of S its number, for the choices σ, so that the constructs mean what they should. S has the parts of its
programs too. Not every program has a number: with Y (lam x. x + 1) in S there is no V. -/
structure Valued (S : Addr → Env K → Term K → Prop) (V : Addr → Env K → Term K → K) : Prop where
  head : ∀ {p ρ t p' ρ' t'}, S p ρ t → Head L σ p ρ t p' ρ' t' → S p' ρ' t' ∧ V p ρ t = V p' ρ' t'
  rat : ∀ {p ρ q}, S p ρ (.rat q) → V p ρ (.rat q) = q
  cons : ∀ {p ρ a b t}, S p ρ (.cons a b t) → S (0 :: p) ρ t ∧ V p ρ (.cons a b t) = consOf a b (V (0 :: p) ρ t)
  tail : ∀ {p ρ a b t}, S p ρ (.tail a b t) → S (0 :: p) ρ t ∧ V p ρ (.tail a b t) = tailOf a b (V (0 :: p) ρ t)
  op : ∀ {p ρ f t u}, S p ρ (.op f t u) → (S (0 :: p) ρ t ∧ S (1 :: p) ρ u) ∧
    V p ρ (.op f t u) = f (V (0 :: p) ρ t) (V (1 :: p) ρ u)
  limit : ∀ {p ρ t} n, S p ρ (.limit t) → S (n :: p) ρ (.app t (.nat n)) ∧
    V (n :: p) ρ (.app t (.nat n)) - half n ≤ V p ρ (.limit t) ∧ V p ρ (.limit t) ≤ V (n :: p) ρ (.app t (.nat n)) + half n

variable {L σ}

theorem ask_sound {S : Addr → Env K → Term K → Prop} {V : Addr → Env K → Term K → K} (hv : Valued L σ S V) {ε p ρ t}
    {J : Ival K} (s : S p ρ t) : Ask L σ ε p ρ t J → J.Has (V p ρ t)
  | .head h a => by rw [(hv.head s h).2]; exact ask_sound hv (hv.head s h).1 a
  | .kept a _ => ask_sound hv s a
  | .rat _ => by rw [hv.rat s]; constructor <;> grind
  | .known hab _ => by rw [(hv.cons s).2]; exact cons_in hab _
  | .cons hab a _ => by rw [(hv.cons s).2]; exact has_map (fun _ _ => cons_mono hab) (ask_sound hv (hv.cons s).1 a)
  | .tail hab a _ => by rw [(hv.tail s).2]; exact has_map (fun _ _ => tail_mono hab) (ask_sound hv (hv.tail s).1 a)
  | .op a b hf _ => by
    rw [(hv.op s).2]; exact hf _ _ (ask_sound hv (hv.op s).1.1 a) (ask_sound hv (hv.op s).1.2 b)
  | .limit (n := n) _ a _ => by
    have := hv.limit n s
    have h := ask_sound hv this.1 a
    simp only [Ival.Has] at h ⊢
    grind

/-- Each answer of a test is a right one. -/
theorem test_left {S : Addr → Env K → Term K → Prop} {V : Addr → Env K → Term K → K} (hv : Valued L σ S V) {p ρ l r t}
    (s : S (0 :: p) ρ t) : Eval L σ p ρ (.rtest l r t) (.bool true) → V (0 :: p) ρ t < r
  | .left a h _ => by have := (ask_sound hv s a).2; grind
  | .head h _ => by cases h
theorem test_right {S : Addr → Env K → Term K → Prop} {V : Addr → Env K → Term K → K} (hv : Valued L σ S V) {p ρ l r t}
    (s : S (0 :: p) ρ t) : Eval L σ p ρ (.rtest l r t) (.bool false) → l < V (0 :: p) ρ t
  | .right a h _ => by have := (ask_sound hv s a).1; grind
  | .head h _ => by cases h

theorem half_pos (n : Nat) : (0 : K) ≤ half n := by
  have := Ball.pow_pos (K := K) n
  unfold half
  refine Ball.le_of_mul this ?_
  have : (2 : K) ^ n ≠ 0 := by grind
  grind
theorem half_succ (n : Nat) : (half n : K) = 2 * half (n + 1) := by
  have := Ball.pow_pos (K := K) n
  have : (2 : K) ^ (n + 1) = 2 ^ n * 2 := by grind
  unfold half; rw [this]; grind
theorem scale_le {a x y δ ε : K} (ha : 0 < a) (h : y - x ≤ δ) (e : 2 * δ ≤ a * ε) : (2 * y) / a - (2 * x) / a ≤ ε := by
  refine Ball.le_of_mul ha ?_
  have : a ≠ 0 := by grind
  have : ((2 * y) / a - (2 * x) / a) * a = 2 * y - 2 * x := by grind
  rw [this]; grind

/-- An answer is an interval, and no wider than ε. -/
theorem ask_width {ε p ρ t} {J : Ival K} : Ask L σ ε p ρ t J → J.lo ≤ J.hi ∧ J.hi - J.lo ≤ ε
  | .head _ a => ask_width a
  | .kept a h => by have := ask_width a; grind
  | .rat h => by grind
  | .known h w => ⟨h, w⟩
  | .cons hab r h => ⟨cons_mono hab (ask_width r).1, h⟩
  | .tail hab r h => ⟨tail_mono hab (ask_width r).1, h⟩
  | .op a b hf h => by
    have := hf _ _ ⟨by grind, (ask_width a).1⟩ ⟨by grind, (ask_width b).1⟩
    exact ⟨Std.le_trans this.1 this.2, h⟩
  | .limit (n := n) _ a h => by have := ask_width a; have := half_pos (K := K) n; grind

/-- How exactly the part has to be asked for, at most: for `cons` and for `tail`. -/
theorem cons_bits {ε δ p ρ a b t} {J : Ival K} (hab : a ≤ b) (h : (b - a) * δ ≤ 2 * ε) (r : Ask L σ δ (0 :: p) ρ t J) :
    Ask L σ ε p ρ (.cons a b t) (J.map (consOf a b)) := by
  obtain ⟨o, w⟩ := ask_width r
  refine .cons hab r ?_
  have b0 : 0 ≤ b - a := by grind
  have := mul_mono b0 w
  have := mul_mono b0 (cut_near o)
  simp only [consOf]; grind
theorem tail_bits {ε δ p ρ a b t} {J : Ival K} (hab : a < b) (h : 2 * δ ≤ (b - a) * ε) (r : Ask L σ δ (0 :: p) ρ t J) :
    Ask L σ ε p ρ (.tail a b t) (J.map (tailOf a b)) := by
  obtain ⟨o, w⟩ := ask_width r
  refine .tail hab r ?_
  have b0 : 0 < b - a := by grind
  have := scale_le b0 w h
  have := cut_near (div_mono b0 (show 2 * J.lo - a - b ≤ 2 * J.hi - a - b by grind))
  have : b - a ≠ 0 := by grind
  simp only [tailOf]; grind

/-! ### What does not depend on how exactly numbers are asked for -/

mutual
theorem head_unique {p ρ} {t : Term K} {p1 ρ1 t1 p2 ρ2 t2} : Head L σ p ρ t p1 ρ1 t1 → Head L σ p ρ t p2 ρ2 t2 →
    p1 = p2 ∧ ρ1 = ρ2 ∧ t1 = t2
  | .var h, h' => by cases h' with | var h' => exact get_unique h h'
  | .app h, h' => by cases h' with | app h' => cases eval_unique h h'; exact ⟨rfl, rfl, rfl⟩
  | .fix h, h' => by cases h' with | fix h' => cases eval_unique h h'; exact ⟨rfl, rfl, rfl⟩
  | .iteTrue h, h' => by
    cases h' with
    | iteTrue h' => exact ⟨rfl, rfl, rfl⟩
    | iteFalse h' => cases eval_unique h h'
  | .iteFalse h, h' => by
    cases h' with
    | iteTrue h' => cases eval_unique h h'
    | iteFalse h' => exact ⟨rfl, rfl, rfl⟩
  | .share, h' => by cases h'; exact ⟨rfl, rfl, rfl⟩
theorem eval_unique {p ρ} {t : Term K} {v w} : Eval L σ p ρ t v → Eval L σ p ρ t w → v = w
  | .head h a, e => by
    cases e with
    | head h' a' => obtain ⟨rfl, rfl, rfl⟩ := head_unique h h'; exact eval_unique a a'
    | _ => cases h
  | .lam, e => by cases e with | head h' _ => cases h' | lam => rfl
  | .nat, e => by cases e with | head h' _ => cases h' | nat => rfl
  | .bool, e => by cases e with | head h' _ => cases h' | bool => rfl
  | .succ a, e => by cases e with | head h' _ => cases h' | succ a' => cases eval_unique a a'; rfl
  | .pred a, e => by cases e with | head h' _ => cases h' | pred a' => cases eval_unique a a'; rfl
  | .isZero a, e => by cases e with | head h' _ => cases h' | isZero a' => cases eval_unique a a'; rfl
  | .left _ _ s, e => by cases e with | head h' _ => cases h' | left => rfl | right _ _ s' => rw [s] at s'; cases s'
  | .right _ _ s, e => by cases e with | head h' _ => cases h' | right => rfl | left _ _ s' => rw [s] at s'; cases s'
end

/-! ### Coherence -/

variable (L σ) in
open Classical in
/-- What t is if one looks k steps deep and takes 0 for all that lies deeper. -/
noncomputable def look : Nat → Addr → Env K → Term K → K
  | 0, _, _, _ => 0
  | k + 1, p, ρ, t =>
    if h : ∃ s : Addr × Env K × Term K, Head L σ p ρ t s.1 s.2.1 s.2.2 then
      let s := choose h
      look k s.1 s.2.1 s.2.2
    else match t with
      | .rat q => q
      | .cons a b t => consOf a b (look k (0 :: p) ρ t)
      | .tail a b t => tailOf a b (look k (0 :: p) ρ t)
      | .op f t u => f (look k (0 :: p) ρ t) (look k (1 :: p) ρ u)
      | _ => 0

theorem look_head {k p ρ p' ρ' t'} {t : Term K} (h : Head L σ p ρ t p' ρ' t') :
    look L σ (k + 1) p ρ t = look L σ k p' ρ' t' := by
  have e : ∃ s : Addr × Env K × Term K, Head L σ p ρ t s.1 s.2.1 s.2.2 := ⟨(p', ρ', t'), h⟩
  rw [look, dite_eq_left e]
  obtain ⟨h1, h2, h3⟩ := head_unique (Classical.choose_spec e) h
  dsimp only
  rw [h1, h2, h3]

theorem no_head {p ρ} {t : Term K} (h : ∀ p' ρ' t', ¬Head L σ p ρ t p' ρ' t') :
    ¬∃ s : Addr × Env K × Term K, Head L σ p ρ t s.1 s.2.1 s.2.2 := fun ⟨_, e⟩ => h _ _ _ e

theorem look_rat {k p ρ} {q : K} : look L σ (k + 1) p ρ (.rat q) = q := by
  rw [look, dite_eq_right (no_head (by intro _ _ _ h; cases h))]
theorem look_cons {k p ρ a b} {t : Term K} : look L σ (k + 1) p ρ (.cons a b t) = consOf a b (look L σ k (0 :: p) ρ t) := by
  rw [look, dite_eq_right (no_head (by intro _ _ _ h; cases h))]
theorem look_tail {k p ρ a b} {t : Term K} : look L σ (k + 1) p ρ (.tail a b t) = tailOf a b (look L σ k (0 :: p) ρ t) := by
  rw [look, dite_eq_right (no_head (by intro _ _ _ h; cases h))]
theorem look_op {k p ρ f} {t u : Term K} :
    look L σ (k + 1) p ρ (.op f t u) = f (look L σ k (0 :: p) ρ t) (look L σ k (1 :: p) ρ u) := by
  rw [look, dite_eq_right (no_head (by intro _ _ _ h; cases h))]

theorem deeper {P : Nat → Prop} {Q : Nat → Prop} (h : ∃ N, ∀ k, N ≤ k → P k) (hs : ∀ k, P k → Q (k + 1)) :
    ∃ N, ∀ k, N ≤ k → Q k := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact hs j (h j (by omega))

/-- An answer holds what t is k steps deep, from some k on. -/
theorem ask_look (hL : ¬L) {ε p ρ t} {J : Ival K} : Ask L σ ε p ρ t J → ∃ N, ∀ k, N ≤ k → J.Has (look L σ k p ρ t)
  | .head h a => deeper (ask_look hL a) fun k h' => by rw [look_head h]; exact h'
  | .kept a _ => ask_look hL a
  | .rat _ => deeper (P := fun _ => True) ⟨0, fun _ _ => trivial⟩ fun k _ => by rw [look_rat]; constructor <;> grind
  | .known hab _ => deeper (P := fun _ => True) ⟨0, fun _ _ => trivial⟩ fun k _ => by rw [look_cons]; exact cons_in hab _
  | .cons hab a _ => deeper (ask_look hL a) fun k h => by rw [look_cons]; exact has_map (fun _ _ => cons_mono hab) h
  | .tail hab a _ => deeper (ask_look hL a) fun k h => by rw [look_tail]; exact has_map (fun _ _ => tail_mono hab) h
  | .op a b hf _ => by
    obtain ⟨N, ha⟩ := ask_look hL a
    obtain ⟨M, hb⟩ := ask_look hL b
    exact deeper (P := fun k => _ ∧ _) ⟨N + M, fun k hk => ⟨ha k (by omega), hb k (by omega)⟩⟩
      fun k h => by rw [look_op]; exact hf _ _ h.1 h.2
  | .limit l _ _ => (hL l).elim

/-- **Coherence.** Any answers of one program have a number in common, however exactly each was asked for. -/
theorem common (hL : ¬L) {p ρ} {t : Term K} (Js : List (Ival K)) (h : ∀ J ∈ Js, ∃ ε, Ask L σ ε p ρ t J) :
    ∃ x, ∀ J ∈ Js, J.Has x := by
  suffices ∃ N, ∀ k, N ≤ k → ∀ J ∈ Js, J.Has (look L σ k p ρ t) by
    obtain ⟨N, h⟩ := this; exact ⟨_, h N (Nat.le_refl N)⟩
  induction Js with
  | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
  | cons J Js ih =>
    obtain ⟨N, hN⟩ := ih fun J hJ => h J (.tail _ hJ)
    obtain ⟨ε, a⟩ := h J (.head _)
    obtain ⟨M, hM⟩ := ask_look hL a
    refine ⟨N + M, fun k hk I hI => ?_⟩
    cases hI with
    | head => exact hM k (by omega)
    | tail _ hI => exact hN k (by omega) I hI

/-- Every set that is not empty and has a bound has a least one: the real numbers have this. -/
def Complete (K : Type) [LE K] : Prop :=
  ∀ S : K → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) → ∃ s, (∀ x, S x → x ≤ s) ∧ ∀ b, (∀ x, S x → x ≤ b) → s ≤ b

/-- If K is complete, one number is in all answers that a program can ever give. -/
theorem one_number (hK : Complete K) (hL : ¬L) (p : Addr) (ρ : Env K) (t : Term K) :
    ∃ x, ∀ ε J, Ask L σ ε p ρ t J → J.Has x := by
  have two : ∀ {ε δ I J}, Ask L σ ε p ρ t I → Ask L σ δ p ρ t J → I.lo ≤ J.hi := by
    intro ε δ I J a b
    obtain ⟨x, h⟩ := common hL [I, J] (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨_, a⟩
      · exact ⟨_, b⟩)
    have h1 := (h I (by simp)).1
    have h2 := (h J (by simp)).2
    grind
  by_cases e : ∃ ε J, Ask L σ ε p ρ t J
  · obtain ⟨ε, J, a⟩ := e
    obtain ⟨s, up, least⟩ := hK (fun x => ∃ δ I, Ask L σ δ p ρ t I ∧ I.lo = x) ⟨_, _, _, a, rfl⟩
      ⟨J.hi, by rintro x ⟨δ, I, b, rfl⟩; exact two b a⟩
    exact ⟨s, fun δ I b => ⟨up _ ⟨_, _, b, rfl⟩, least _ (by rintro x ⟨_, _, c, rfl⟩; exact two c b)⟩⟩
  · exact ⟨0, fun ε J a => (e ⟨ε, J, a⟩).elim⟩

/-- And if the program can be asked as exactly as one likes, there is no other one. -/
theorem only_one {p ρ} {t : Term K} (h : ∀ ε, 0 < ε → ∃ J, Ask L σ ε p ρ t J) {x y : K}
    (hx : ∀ ε J, Ask L σ ε p ρ t J → J.Has x) (hy : ∀ ε J, Ask L σ ε p ρ t J → J.Has y) : x = y := by
  have le : ∀ {x y : K}, (∀ ε J, Ask L σ ε p ρ t J → J.Has x) → (∀ ε J, Ask L σ ε p ρ t J → J.Has y) → x ≤ y := by
    intro x y hx hy
    by_cases o : x ≤ y
    · exact o
    · obtain ⟨J, a⟩ := h ((x - y) / 2) (by grind)
      have := ask_width a
      have := (hx _ _ a).2
      have := (hy _ _ a).1
      grind
  have := le hx hy
  have := le hy hx
  grind

/-! ### Examples -/

/-- `let x = M in x - x` never excludes 0, whatever M is and does. -/
theorem let_same (hL : ¬L) {ε p ρ} {t : Term K} {J : Ival K}
    (a : Ask L σ ε p ρ (.share t (.op (fun x y => x - y) (.var 0) (.var 0))) J) : J.Has 0 := by
  obtain ⟨N, h⟩ := ask_look hL a
  have h := h (N + 3) (by omega)
  rw [look_head .share, look_op, look_head (.var .one), look_head (.var .one)] at h
  have e : ∀ x : K, x - x = 0 := by intro x; grind
  rw [e] at h
  exact h
end

/-- M is 0 or 1, for both are right answers of its test. -/
def either : Term Rat := .ite (.rtest 0 1 (.rat (1 / 2))) (.rat 0) (.rat 1)
/-- (lam x. x - x) M: the two x answer differently here, since they are not one number. -/
def byName : Term Rat := .app (.lam (.op (fun x y => x - y) (.var 0) (.var 0))) either

theorem name_differs : ∃ σ, Ask False σ 0 [] .nil byName ⟨1, 1⟩ := by
  let σ : Choice Rat := fun p _ _ => p == [0, 0, 1, 1]
  have half_known {δ : Rat} {p} (h : 0 ≤ δ) : Ask False σ δ p .nil (.rat (1 / 2)) ⟨1 / 2, 1 / 2⟩ := .rat h
  have first : Ask False σ 0 [0, 1] (.name either .nil .nil) (.var 0) ⟨1, 1⟩ :=
    .head (.var .name) (.head (.iteFalse (.right (half_known (show (0 : Rat) ≤ 1 by grind)) (show (0 : Rat) < 1 / 2 by grind) rfl)) (.rat (by grind)))
  have second : Ask False σ 0 [1, 1] (.name either .nil .nil) (.var 0) ⟨0, 0⟩ :=
    .head (.var .name) (.head (.iteTrue (.left (half_known (show (0 : Rat) ≤ 1 by grind)) (show (1 / 2 : Rat) < 1 by grind) rfl)) (.rat (by grind)))
  refine ⟨σ, .head (.app .lam) (.op first second ?_ (by grind))⟩
  intro x y hx hy
  simp only [Ival.Has] at *
  grind

/-- A program that never ends and gives a bit in each step: Y (lam x. cons [0, 1] x). -/
def top : Term Rat := .fix (.lam (.cons 0 1 (.var 0)))
theorem top_step (σ : Choice Rat) (p : Addr) : Head False σ p .nil top (1 :: p) (.name top .nil .nil) (.cons 0 1 (.var 0)) := .fix .lam

/-- Its number is 1: so `Valued` can be met, by a program that calls itself for ever. -/
theorem top_valued (σ : Choice Rat) :
    Valued False σ (fun _ ρ t => t = top ∧ ρ = .nil ∨ ρ = .name top .nil .nil ∧ (t = .cons 0 1 (.var 0) ∨ t = .var 0)) (fun _ _ _ => 1) where
  head := by
    rintro p ρ t p' ρ' t' (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩) h
    · obtain ⟨rfl, rfl, rfl⟩ := head_unique h (top_step σ p); exact ⟨.inr ⟨rfl, .inl rfl⟩, rfl⟩
    · cases h
    · cases h with | var h => cases h; exact ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  rat := by rintro p ρ q (⟨h, _⟩ | ⟨_, h | h⟩) <;> cases h
  cons := by
    rintro p ρ a b t (⟨h, _⟩ | ⟨rfl, h | h⟩) <;> cases h
    exact ⟨.inr ⟨rfl, .inr rfl⟩, by unfold consOf cut; grind⟩
  tail := by rintro p ρ a b t (⟨h, _⟩ | ⟨_, h | h⟩) <;> cases h
  op := by rintro p ρ f t u (⟨h, _⟩ | ⟨_, h | h⟩) <;> cases h
  limit := by rintro p ρ t n (⟨h, _⟩ | ⟨_, h | h⟩) <;> cases h

/-- It answers, as exactly as one likes, though it never ends. -/
theorem top_answers (σ : Choice Rat) (n : Nat) : ∀ p, ∃ J, Ask False σ (half n) p .nil top J := by
  induction n with
  | zero => exact fun p => ⟨_, .head (top_step σ p) (.known (by grind) (by unfold half; grind))⟩
  | succ n ih =>
    intro p
    obtain ⟨J, a⟩ := ih (0 :: 0 :: 1 :: p)
    exact ⟨_, .head (top_step σ p) (cons_bits (by grind) (by have := half_succ (K := Rat) n; grind) (.head (.var .name) a))⟩

theorem top_is_one {σ ε J} (h : Ask False σ ε [] .nil top J) : J.Has 1 := ask_sound (top_valued σ) (.inl ⟨rfl, rfl⟩) h

/-- The program of section 7 of the paper, on which lib/lrt.edoxa found no answer: rtest 0 1/2 (cons [-1, -1/2] Ω). -/
def omega : Term Rat := .fix (.lam (.var 0))
example : Eval False (fun _ _ _ => true) [] .nil (.rtest 0 (1 / 2) (.cons (-1) (-1 / 2) omega)) (.bool true) :=
  .left (ε := 1) (J := ⟨-1, -1 / 2⟩) (.known (by grind) (by grind)) (by grind) rfl

end Edoxa.Lrt
