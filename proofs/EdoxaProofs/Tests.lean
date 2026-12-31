/-
Tests inside of a number that is given by a goal (runtime/nodes.cc: Run, Choices, edoxa_node_test, edoxa_node_settle; graph_test and
graph_solution in lib/precise_reals.edoxa; rtest in lib/creals.edoxa).

Such a goal is run again and again, with more and more bits, and by several processes at the same time. A test in it may have two
right answers, and which of them a run finds depends on its bits. So the first run that decides a test writes down what it offers, by its
place in the run, and all others take that. Here is proved that this makes it one number, and that some tests need not be written down:
those that the *first ball* of their number decides, a ball that is computed when the number is made and depends on nothing else.

* `runs_agree`      **all runs of a goal that come to an end give the same**, whatever they do at the same time and in which order
* `run_right`       and it is something that the goal gives with right answers
* `stays`           what is written down does not change
* `must_be_fixed`   an answer that is not written down must not depend on the run: with two runs that see different things at once, both
                    right, one goal gives two numbers. So the ball that is kept in a slot may not be used in this way
* `fold_sound`, `first_sound`, `tells_right`   constants, the first ball, and what it tells of a number are right
* `creal_one`       both together, for the tests of `creal`

A goal is a tree: a test, with the rest for each thing it may offer (left, right or both: backtracking tries both and does not
take the test back, so all of this is in the rest). That a goal depends on nothing but these answers is an assumption; the compiler
checks that it only computes. Not modelled: tests in other processes that the goal starts, which are not written down, before and now.
Without quick answers (`seen` is none for all) it is what the runtime did before. `Compare.lean` compares `tells` with the runtime.
π has a first ball that stands in the runtime: it is the one that is proved right (`pi_ball`, `pi_stands`).
-/
import EdoxaProofs.Graph
import EdoxaProofs.PrecisePi
import EdoxaProofs.QuickLog256
import EdoxaProofs.QuickArctan256
namespace Edoxa.Tests
open Lean.Grind

/-! ### Goals that are run several times -/

/-- Q: the tests; A: what a test may offer; X: what the goal gives. -/
inductive Goal (Q A X : Type) where
  | done (x : X)
  | test (q : Q) (rest : A → Goal Q A X)

section
variable {Q A X : Type}

/-- Where a run is: the place of its next test that is written down, and what is left of the goal. -/
structure Point (Q A X : Type) where
  place : Nat
  left : Goal Q A X

/-- `written`: what is written down at each place. `at_`: where any run is, or has been. -/
structure State (Q A X : Type) where
  written : Nat → Option A
  at_ : Point Q A X → Prop

variable (seen : Q → Option A) (offers : Q → A → Prop) (G : Goal Q A X)

/-- The next test of a run, if its answer is seen at once or written down. -/
inductive Move (w : Nat → Option A) : Point Q A X → Point Q A X → Prop where
  | seen {n q k a} : seen q = some a → Move w ⟨n, .test q k⟩ ⟨n, k a⟩
  | written {n q k a} : seen q = none → w n = some a → Move w ⟨n, .test q k⟩ ⟨n + 1, k a⟩

def State.first : State Q A X := { written := fun _ => none, at_ := fun c => c = ⟨0, G⟩ }

/-- What one of the runs may do next. That a run stops, or a new one starts, needs no step: all points stay in `at_`. -/
inductive Step : State Q A X → State Q A X → Prop where
  | move {s c d} : s.at_ c → Move seen s.written c d → Step s { s with at_ := fun e => s.at_ e ∨ e = d }
  /-- it finds what the test offers, and nobody was faster (compare_exchange) -/
  | write {s n q k a} : s.at_ ⟨n, .test q k⟩ → seen q = none → s.written n = none → offers q a →
      Step s { written := fun m => if m = n then some a else s.written m, at_ := fun e => s.at_ e ∨ e = ⟨n + 1, k a⟩ }

inductive Reach : State Q A X → Prop where
  | first : Reach (.first G)
  | next {s t} : Reach s → Step seen offers s t → Reach t

/-- The way from the start, with these answers. -/
inductive Walk (w : Nat → Option A) : Point Q A X → Prop where
  | start : Walk w ⟨0, G⟩
  | next {c d} : Walk w c → Move seen w c d → Walk w d

variable {seen offers G}

theorem move_unique {w : Nat → Option A} {c d e : Point Q A X} (h : Move seen w c d) (h' : Move seen w c e) : d = e := by
  cases h <;> cases h' <;> simp_all

/-- Of two points on the way, one is behind the other. -/
inductive After (w : Nat → Option A) (c : Point Q A X) : Point Q A X → Prop where
  | here : After w c c
  | next {d e} : After w c d → Move seen w d e → After w c e

theorem after_or {w : Nat → Option A} {c d e : Point Q A X} (h : After (seen := seen) w c d) (m : Move seen w c e) :
    d = c ∨ After (seen := seen) w e d := by
  induction h with
  | here => exact .inl rfl
  | next _ m' ih =>
    rcases ih with rfl | ih
    · rw [move_unique m m']; exact .inr .here
    · exact .inr (.next ih m')

theorem walk_line {w : Nat → Option A} {c d : Point Q A X} (h : Walk seen G w c) (h' : Walk seen G w d) :
    After (seen := seen) w c d ∨ After (seen := seen) w d c := by
  induction h with
  | start =>
    left
    induction h' with
    | start => exact .here
    | next _ m ih => exact .next ih m
  | next _ m ih =>
    rcases ih with ih | ih
    · rcases after_or ih m with rfl | ih
      · exact .inr (.next .here m)
      · exact .inl ih
    · exact .inr (.next ih m)

/-- Nothing comes after the end. -/
theorem after_done {w : Nat → Option A} {n : Nat} {x : X} {d : Point Q A X} (h : After (seen := seen) w ⟨n, .done x⟩ d) :
    d = ⟨n, .done x⟩ := by
  induction h with
  | here => rfl
  | next _ m ih => subst ih; cases m

theorem walk_more {w w' : Nat → Option A} (h : ∀ n a, w n = some a → w' n = some a) {c : Point Q A X} (r : Walk seen G w c) :
    Walk seen G w' c := by
  induction r with
  | start => exact .start
  | next _ m ih =>
    refine .next ih ?_
    cases m with
    | seen e => exact .seen e
    | written e f => exact .written e (h _ _ f)

theorem stays_step {s t : State Q A X} (h : Step seen offers s t) {n : Nat} {a : A} (e : s.written n = some a) :
    t.written n = some a := by
  cases h with
  | move _ _ => exact e
  | write _ _ f _ =>
    dsimp only
    split
    · next g => subst g; rw [f] at e; cases e
    · exact e

/-- What is written down does not change. -/
theorem stays {s t : State Q A X} (h : Step seen offers s t) {c : Point Q A X} (r : Walk seen G s.written c) :
    Walk seen G t.written c := walk_more (fun _ _ => stays_step h) r

theorem reach_walk {s : State Q A X} (h : Reach seen offers G s) : ∀ c, s.at_ c → Walk seen G s.written c := by
  induction h with
  | first => intro c e; cases e; exact .start
  | next _ st ih =>
    intro c
    have old := fun c (e : _) => stays st (ih c e)
    cases st with
    | move a m =>
      rintro (e | rfl)
      · exact old c e
      · exact .next (ih _ a) m
    | @write n q k a p e f o =>
      rintro (e' | rfl)
      · exact old c e'
      · exact .next (old _ p) (.written e (by simp))

/-- **All runs that come to an end give the same.** `at_` has the runs of the past too, so also an earlier request and a later one. -/
theorem runs_agree {s : State Q A X} (h : Reach seen offers G s) {n m : Nat} {x y : X} (hx : s.at_ ⟨n, .done x⟩)
    (hy : s.at_ ⟨m, .done y⟩) : x = y ∧ n = m := by
  rcases walk_line (reach_walk h _ hx) (reach_walk h _ hy) with a | a <;> (have := after_done a; cases this; exact ⟨rfl, rfl⟩)

/-- The goal gives x, if its tests get right answers. -/
inductive Gives (Right : Q → A → Prop) : Goal Q A X → X → Prop where
  | done {x} : Gives Right (.done x) x
  | test {q k a x} : Right q a → Gives Right (k a) x → Gives Right (.test q k) x

theorem run_right {Right : Q → A → Prop} (hs : ∀ q a, seen q = some a → Right q a) (ho : ∀ q a, offers q a → Right q a)
    {s : State Q A X} (h : Reach seen offers G s) {n : Nat} {x : X} (hx : s.at_ ⟨n, .done x⟩) : Gives Right G x := by
  have all : ∀ c, s.at_ c → ∀ x, Gives Right c.left x → Gives Right G x := by
    clear hx
    -- each answer that is written down was offered to the test at this place, on the only way there is
    have key : (∀ c, s.at_ c → ∀ x, Gives Right c.left x → Gives Right G x) ∧
        ∀ n q k a, Walk seen G s.written ⟨n, .test q k⟩ → seen q = none → s.written n = some a → Right q a := by
      induction h with
      | first => exact ⟨fun c e x g => by cases e; exact g, fun _ _ _ _ _ _ e => by cases e⟩
      | @next s t r st ih =>
        cases st with
        | @move c d a m =>
          refine ⟨?_, ih.2⟩
          rintro e (e' | rfl) x g
          · exact ih.1 e e' x g
          · refine ih.1 c a x ?_
            cases m with
            | seen e => exact .test (hs _ _ e) g
            | written e f => exact .test (ih.2 _ _ _ _ (reach_walk r _ a) e f) g
        | @write n q k a p e f o =>
          have old := reach_walk r _ p
          refine ⟨?_, ?_⟩
          · rintro c (e' | rfl) x g
            · exact ih.1 c e' x g
            · exact ih.1 _ p x (.test (ho _ _ o) g)
          · intro m q' k' b wk e' f'
            dsimp only at f'
            split at f'
            · next g =>
              cases f'; subst g
              -- both are at the place m, and a run that is there waits for what is written
              have new : Walk seen G (fun l => if l = m then some a else s.written l) ⟨m, .test q k⟩ :=
                walk_more (fun l b h => by split
                                           · next g => subst g; rw [f] at h; cases h
                                           · exact h) old
              have far : ∀ {w : Nat → Option A} {q : Q} {k : A → Goal Q A X} {d : Point Q A X}, seen q = none →
                  After (seen := seen) w ⟨m, .test q k⟩ d → d = ⟨m, .test q k⟩ ∨ m < d.place := by
                intro w q k d e h
                induction h with
                | here => exact .inl rfl
                | next _ m' ih =>
                  rcases ih with rfl | ih
                  · cases m' with
                    | seen e2 => rw [e] at e2; cases e2
                    | written _ _ => exact .inr (Nat.lt_succ_self _)
                  · cases m' with
                    | seen _ => exact .inr ih
                    | written _ _ => exact .inr (Nat.lt_succ_of_lt ih)
              rcases walk_line new wk with l | l
              · rcases far e l with g | g
                · cases g; exact ho _ _ o
                · exact absurd g (Nat.lt_irrefl _)
              · rcases far e' l with g | g
                · cases g; exact ho _ _ o
                · exact absurd g (Nat.lt_irrefl _)
            · next g =>
              refine ih.2 m q' k' b ?_ e' f'
              -- the way to a place that was written before does not need the new answer: else it would go through n
              have keep : ∀ d, Walk seen G (fun l => if l = n then some a else s.written l) d →
                  Walk seen G s.written d ∨ n < d.place := by
                intro d r
                induction r with
                | start => exact .inl .start
                | @next c d _ m' ih =>
                  cases m' with
                  | seen e =>
                    rcases ih with ih | ih
                    · exact .inl (.next ih (.seen e))
                    · exact .inr ih
                  | @written i _ _ _ e f =>
                    rcases ih with ih | ih
                    · split at f
                      · next g => subst g; exact .inr (Nat.lt_succ_self _)
                      · exact .inl (.next ih (.written e f))
                    · exact .inr (Nat.lt_succ_of_lt ih)
              rcases keep _ wk with l | l
              · exact l
              · -- nothing is written beyond n, where nothing was written
                exact absurd f' (by rw [beyond r f m (Nat.le_of_lt l)]; simp)
    exact key.1
  exact all _ hx x .done
where
  beyond {s : State Q A X} (r : Reach seen offers G s) {n : Nat} (f : s.written n = none) : ∀ m, n ≤ m → s.written m = none := by
    have both : (∀ n, s.written n = none → ∀ m, n ≤ m → s.written m = none) ∧
        ∀ c, s.at_ c → ∀ m, m < c.place → s.written m ≠ none := by
      clear f
      induction r with
      | first => exact ⟨fun _ _ _ _ => rfl, fun c e m l => by cases e; exact absurd l (Nat.not_lt_zero _)⟩
      | next _ st ih =>
        cases st with
        | @move c d a m' =>
          refine ⟨ih.1, ?_⟩
          rintro e (e' | rfl) m l
          · exact ih.2 e e' m l
          · cases m' with
            | seen _ => exact ih.2 _ a m l
            | @written i _ _ b _ f =>
              dsimp only at l
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | rfl
              · exact ih.2 _ a m l
              · rw [f]; simp
        | @write i q k b p e f o =>
          have before := ih.2 _ p
          dsimp only at before ⊢
          refine ⟨?_, ?_⟩
          · intro n g m l
            by_cases ni : n = i
            · rw [ite_eq_left ni] at g; cases g
            · rw [ite_eq_right ni] at g
              have : ¬n < i := fun l => before n l g
              rw [ite_eq_right (by omega)]
              exact ih.1 n g m l
          · rintro c (e' | rfl) m l
            · split
              · simp
              · exact ih.2 c e' m l
            · dsimp only at l
              split
              · simp
              · exact before m (by omega)
    exact both.1 n f

/-- The answers of two runs that see something else at once, both of them right: one goal, one list, two numbers. -/
theorem must_be_fixed : ∃ (G : Goal Unit Bool Nat) (w : Nat → Option Bool) (see : Bool → Unit → Option Bool) (n m : Nat),
    Walk (see true) G w ⟨n, .done 0⟩ ∧ Walk (see false) G w ⟨m, .done 1⟩ :=
  ⟨.test () fun a => .done (if a then 0 else 1), fun _ => some true, fun r _ => if r then none else some false, 1, 0,
    .next .start (.written (a := true) rfl rfl), .next .start (.seen (a := false) rfl)⟩
end

/-! ### The first ball -/

open Edoxa.Ball (Ball Result Holds lit)

inductive Two where
  | add
  | sub
  | mul
  | div

inductive Fn where
  | exp
  | log
  | sin
  | cos
  | arctan

/-- How a number is made. `other`: with an operation that gives no first ball. -/
inductive Made where
  /-- n / d, for d > 0 -/
  | frac (n : Int) (d : Nat)
  | two (o : Two) (s t : Made)
  | neg (s : Made)
  | abs (s : Made)
  | min (s t : Made)
  | max (s t : Made)
  | sqrt (s : Made)
  | fn (f : Fn) (s : Made)
  /-- with a first ball that is known: π -/
  | known (i : Nat) (b : Ball)
  | other (i : Nat)

def Two.run : Two → Ball → Ball → Result Ball
  | .add, x, y => Ball.add x y 64
  | .sub, x, y => Ball.sub x y 64
  | .mul, x, y => Ball.mul x y 64
  | .div, x, y => Ball.div x y 64

def Fn.run : Fn → Ball → Result Ball
  | .exp, x => Ball.exp x 64
  | .log, x => Ball.log x 64
  | .sin, x => Ball.sin x 64
  | .cos, x => Ball.cos x 64
  | .arctan, x => Ball.arctan x 64

/-- It fits into the words of a node. (The runtime leaves out a few more, whose way there does not fit, and very large and wide balls for the functions.) -/
def fits (b : Ball) : Bool := b.m.natAbs < 2 ^ 64 && b.r < 2 ^ 32
def kept : Result Ball → Option Ball
  | .ok b => if fits b then some b else none
  | .error _ => none

/-- `Node::first`, `makeFirst`. -/
def Made.first : Made → Option Ball
  | .frac n d => if d = 1 then kept (.ok (lit n)) else kept (Ball.div (lit n) (lit d) 64)
  | .two o s t => match s.first, t.first with
    | some x, some y => kept (o.run x y)
    | _, _ => none
  | .neg s => Ball.neg <$> s.first
  | .abs s => Ball.abs <$> s.first
  | .min s t => match s.first, t.first with
    | some x, some y => kept (Ball.min x y 64)
    | _, _ => none
  | .max s t => match s.first, t.first with
    | some x, some y => kept (Ball.max x y 64)
    | _, _ => none
  | .sqrt s => match s.first with
    | some x => kept (Ball.sqrt x 64)
    | none => none
  | .fn f s => match s.first with
    | some x => kept (f.run x)
    | none => none
  | .known _ b => some b
  | .other _ => none

/-- `folded`: the operation on two constants. -/
def quotient (o : Two) (a : Int) (b : Nat) (c : Int) (d : Nat) : Int × Int := match o with
  | .add => (a * d + c * b, b * d)
  | .sub => (a * d - c * b, b * d)
  | .mul => (a * c, b * d)
  | .div => if c < 0 then (-a * d, -b * c) else (a * d, b * c)
def fold (o : Two) (a : Int) (b : Nat) (c : Int) (d : Nat) : Option Made :=
  let (n, m) := quotient o a b c d
  let g := Int.gcd n m
  if a.natAbs < 2 ^ 56 ∧ c.natAbs < 2 ^ 56 ∧ 0 < m ∧ ¬(n = 0 ∧ (b ≠ 1 ∨ d ≠ 1)) ∧ n.natAbs < 2 ^ 63 ∧ m < 2 ^ 63 ∧
      (n / g).natAbs < 2 ^ 56 ∧ m / g < 2 ^ 56 then
    some (.frac (n / g) (m / g).toNat)
  else none
/-- `edoxa_node_new` for these operations. -/
def make (o : Two) (s t : Made) : Made := match s, t with
  | .frac a b, .frac c d => (fold o a b c d).getD (.two o s t)
  | _, _ => .two o s t
def makeNeg : Made → Made
  | .frac n d => if n.natAbs < 2 ^ 56 ∧ ¬(n = 0 ∧ d ≠ 1) then .frac (-n) d else .neg (.frac n d)
  | s => .neg s
def makeAbs : Made → Made
  | .frac n d => if n.natAbs < 2 ^ 56 ∧ ¬(n = 0 ∧ d ≠ 1) then .frac n.natAbs d else .abs (.frac n d)
  | s => .abs s

/-- What a test offers. -/
structure Offer where
  left : Bool
  right : Bool
  deriving DecidableEq

/-- a * 2^e < b (`compareShifted`). -/
def less (a e b : Int) : Bool := if 0 ≤ e then a * 2 ^ e.toNat < b else a < b * 2 ^ (-e).toNat

/-- `edoxa_node_tells`, for the bounds n / d and m / c. -/
def tells (t : Made) (n : Int) (d : Nat) (m : Int) (c : Nat) : Option Offer :=
  let some' (l r : Bool) : Option Offer := if l || r then some ⟨l, r⟩ else none
  match t with
  | .frac a b => some' (a * c < m * b) (n * b < a * d)
  | t => match t.first with
    | some x => some' (less ((x.m + x.r) * c) x.e m) (less (-((x.m - x.r) * d)) x.e (-n))
    | none => none

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
open Edoxa.Ball

def Two.fn : Two → K → K → K
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

/-- x is this function of y, where the functions are given by the laws that prove their balls right. -/
def Fn.Is : Fn → K → K → Prop
  | .exp, y, x => ∃ e : K → K, IsExp e ∧ x = e y
  | .log, y, x => ∃ e ln : K → K, IsExp e ∧ Archimedean K ∧ IsLog e ln ∧ x = ln y
  | .sin, y, x => ∃ sn cs : K → K, IsTrig sn cs ∧ x = sn y
  | .cos, y, x => ∃ sn cs : K → K, IsTrig sn cs ∧ x = cs y
  | .arctan, y, x => ∃ sn cs at' : K → K, IsTrig sn cs ∧ IsArctan sn cs at' ∧ x = at' y

/-- x is the number that is made like this, where v has the others. -/
def Stands (v : Nat → K) : Made → K → Prop
  | .frac n d, x => 0 < d ∧ x * ((d : Int) : K) = (n : K)
  | .two o s t, x => ∃ y z, Stands v s y ∧ Stands v t z ∧ x = o.fn y z
  | .neg s, x => ∃ y, Stands v s y ∧ x = -y
  | .abs s, x => ∃ y, Stands v s y ∧ 0 ≤ x ∧ (x = y ∨ x = -y)
  | .min s t, x => ∃ y z, Stands v s y ∧ Stands v t z ∧ IsMin y z x
  | .max s t, x => ∃ y z, Stands v s y ∧ Stands v t z ∧ IsMax y z x
  | .sqrt s, x => ∃ y, Stands v s y ∧ IsRoot y x
  | .fn f s, x => ∃ y, Stands v s y ∧ f.Is y x
  | .known i b, x => x = v i ∧ Holds x b
  | .other i, x => x = v i

theorem pos_cast {d : Nat} (h : 0 < d) : (0 : K) < ((d : Int) : K) := by
  have := lt_cast (K := K) (show (0 : Int) < d by omega)
  rwa [Ring.intCast_zero] at this

theorem fits_kept {r : Result Ball} {b : Ball} (h : kept r = some b) : r = .ok b := by
  unfold kept at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem run_holds {o : Two} {x y : K} {a b c : Ball} (hx : Holds x a) (hy : Holds y b) (h : o.run a b = .ok c) : Holds (o.fn x y) c := by
  cases o
  · exact add_sound hx hy h
  · exact sub_sound hx hy h
  · exact mul_sound hx hy h
  · exact (div_sound hx hy h).2

theorem fn_holds {f : Fn} {x y : K} {a c : Ball} (hy : Holds y a) (hx : f.Is y x) (h : f.run a = .ok c) : Holds x c := by
  cases f
  · obtain ⟨_, he, rfl⟩ := hx; exact exp_sound he (by omega) hy h
  · obtain ⟨_, _, he, ar, hl, rfl⟩ := hx; exact (log_sound he ar hl (by omega) hy h).2
  · obtain ⟨_, _, t, rfl⟩ := hx; exact sin_sound t (by omega) hy h
  · obtain ⟨_, _, t, rfl⟩ := hx; exact cos_sound t (by omega) hy h
  · obtain ⟨_, _, _, t, ha, rfl⟩ := hx; exact arctan_sound t ha (by omega) hy h

theorem first_sound {v : Nat → K} {t : Made} : ∀ {x : K} {b : Ball}, Stands v t x → t.first = some b → Holds x b := by
  induction t with
  | frac n d =>
    intro x b ⟨hd, hx⟩ h
    simp only [Made.first] at h
    split at h
    · next e =>
      subst e
      have := fits_kept h
      cases this
      have : x = (n : K) := by rw [← hx, show ((1 : Nat) : Int) = 1 from rfl, Ring.intCast_one]; grind
      rw [this]; exact lit_sound n
    · have p := pos_cast (K := K) hd
      have := div_sound (lit_sound (K := K) n) (lit_sound (d : Int)) (fits_kept h)
      have e : x = (n : K) / ((d : Int) : K) := by rw [← hx]; grind
      rw [e]; exact this.2
  | two o s t ihs iht =>
    intro x b ⟨y, z, hy, hz, e⟩ h
    simp only [Made.first] at h
    split at h
    · next hs ht => rw [e]; exact run_holds (ihs hy hs) (iht hz ht) (fits_kept h)
    · cases h
  | neg s ih =>
    intro x b ⟨y, hy, e⟩ h
    simp only [Made.first] at h
    cases hs : s.first with
    | none => rw [hs] at h; cases h
    | some c => rw [hs] at h; cases h; rw [e]; exact neg_sound (ih hy hs)
  | abs s ih =>
    intro x b ⟨y, hy, p, e⟩ h
    simp only [Made.first] at h
    cases hs : s.first with
    | none => rw [hs] at h; cases h
    | some c => rw [hs] at h; cases h; exact abs_sound (ih hy hs) p e
  | min s t hs ht =>
    intro x b ⟨y, z, hy, hz, m⟩ h
    simp only [Made.first] at h
    split at h
    · next c d e f => exact min_sound (hs hy e) (ht hz f) m (fits_kept h)
    · cases h
  | max s t hs ht =>
    intro x b ⟨y, z, hy, hz, m⟩ h
    simp only [Made.first] at h
    split at h
    · next c d e f => exact max_sound (hs hy e) (ht hz f) m (fits_kept h)
    · cases h
  | sqrt s hs =>
    intro x b ⟨y, hy, m⟩ h
    simp only [Made.first] at h
    split at h
    · next c e => exact sqrt_sound (hs hy e) m (fits_kept h)
    · cases h
  | fn f s hs =>
    intro x b ⟨y, hy, m⟩ h
    simp only [Made.first] at h
    split at h
    · next c e => exact fn_holds (hs hy e) m (fits_kept h)
    · cases h
  | known i c => intro x b ⟨_, p⟩ h; cases h; exact p
  | other i => intro x b _ h; cases h

/-- The first ball of π, as it stands in the runtime. -/
def piBall : Ball := { m := 14488038916154245684, r := 2, e := -62 }
def gives (r : Result Ball) (b : Ball) : Bool := match r with
  | .ok c => c = b
  | .error _ => false
theorem of_gives {r : Result Ball} {b : Ball} (h : gives r b = true) : r = .ok b := by
  unfold gives at h
  split at h
  · rw [_root_.of_decide_eq_true h]
  · cases h
theorem pi_ball : precisePi 64 = .ok piBall := of_gives (by decide +kernel)
theorem pi_stands {sn cs : K → K} (h : IsTrig sn cs) {v : Nat → K} {i : Nat} (hv : IsPi sn cs (v i)) : Stands v (.known i piBall) (v i) :=
  ⟨rfl, pi_sound h hv (by omega) pi_ball⟩

/-! ### Constants -/

theorem quotient_right {o : Two} {a c : Int} {b d : Nat} {x y : K} (hb : 0 < b) (hd : 0 < d) (hx : x * ((b : Int) : K) = (a : K))
    (hy : y * ((d : Int) : K) = (c : K)) (hm : 0 < (quotient o a b c d).2) :
    o.fn x y * ((quotient o a b c d).2 : K) = ((quotient o a b c d).1 : K) := by
  have pb := pos_cast (K := K) hb
  have pd := pos_cast (K := K) hd
  cases o <;> simp only [quotient, Two.fn] at *
  · simp only [Ring.intCast_mul, Ring.intCast_add]; grind
  · simp only [Ring.intCast_mul, Ring.intCast_sub]; grind
  · simp only [Ring.intCast_mul]; grind
  · split at hm
    · next h =>
      have hc := lt_cast (K := K) h
      rw [Ring.intCast_zero] at hc
      have : y ≠ 0 := by intro e; rw [e] at hy; grind
      rw [ite_eq_left h]
      simp only [Ring.intCast_mul, Ring.intCast_neg]
      rw [← hx, ← hy]; grind
    · next h =>
      have hc : 0 < c := by
        rcases Int.lt_or_eq_of_le (Int.not_lt.mp h) with h | h
        · exact h
        · subst h; simp at hm
      have hc := lt_cast (K := K) hc
      rw [Ring.intCast_zero] at hc
      have : y ≠ 0 := by intro e; rw [e] at hy; grind
      rw [ite_eq_right h]
      simp only [Ring.intCast_mul]
      rw [← hx, ← hy]; grind

theorem fold_sound {v : Nat → K} {o : Two} {a c : Int} {b d : Nat} {x y : K} {t : Made} (hx : Stands v (.frac a b) x)
    (hy : Stands v (.frac c d) y) (h : fold o a b c d = some t) : Stands v t (o.fn x y) := by
  simp only [fold] at h
  split at h
  · next k =>
    cases h
    obtain ⟨-, -, hm, -, -, -, -, -⟩ := k
    have q := quotient_right hx.1 hy.1 hx.2 hy.2 hm
    generalize (quotient o a b c d).1 = n at *
    generalize (quotient o a b c d).2 = m at *
    have dn : ((Int.gcd n m : Nat) : Int) ∣ n := Int.gcd_dvd_left ..
    have dm : ((Int.gcd n m : Nat) : Int) ∣ m := Int.gcd_dvd_right ..
    have g0 : 0 < Int.gcd n m := Int.gcd_pos_of_ne_zero_right n (by omega)
    generalize Int.gcd n m = g at *
    have g1 : (0 : Int) < g := by omega
    obtain ⟨n', rfl⟩ := dn
    obtain ⟨m', rfl⟩ := dm
    have hm' : 0 < m' := Int.pos_of_mul_pos_right hm g1
    rw [Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    have pg := pos_cast (K := K) g0
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simp only [Ring.intCast_mul] at q
    have : (o.fn x y * (m' : K) - (n' : K)) * ((g : Int) : K) = 0 := by grind
    grind
  · cases h

theorem make_sound {v : Nat → K} {o : Two} {s t : Made} {x y : K} (hx : Stands v s x) (hy : Stands v t y) :
    Stands v (make o s t) (o.fn x y) := by
  unfold make
  split
  · next a b c d =>
    cases h : fold o a b c d with
    | none => exact ⟨x, y, hx, hy, rfl⟩
    | some r => exact fold_sound hx hy h
  · exact ⟨x, y, hx, hy, rfl⟩

theorem makeNeg_sound {v : Nat → K} {s : Made} {x : K} (hx : Stands v s x) : Stands v (makeNeg s) (-x) := by
  unfold makeNeg
  split
  · split
    · exact ⟨hx.1, by rw [Ring.intCast_neg, ← hx.2]; grind⟩
    · exact ⟨x, hx, rfl⟩
  · exact ⟨x, hx, rfl⟩

theorem makeAbs_sound {v : Nat → K} {s : Made} {x y : K} (hx : Stands v s x) (hy : 0 ≤ y) (e : y = x ∨ y = -x) :
    Stands v (makeAbs s) y := by
  unfold makeAbs
  split
  · next n d =>
    split
    · have p := pos_cast (K := K) hx.1
      refine ⟨hx.1, ?_⟩
      have h := hx.2
      have q := OrderedRing.mul_nonneg hy (Std.le_of_lt p)
      rcases (by omega : ((n.natAbs : Nat) : Int) = n ∧ 0 ≤ n ∨ ((n.natAbs : Nat) : Int) = -n ∧ n < 0) with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a]
        have b := le_cast (K := K) b
        rw [Ring.intCast_zero] at b
        rcases e with rfl | rfl
        · exact h
        · grind
      · rw [a, Ring.intCast_neg]
        have b := lt_cast (K := K) b
        rw [Ring.intCast_zero] at b
        rcases e with rfl | rfl
        · grind
        · grind
    · exact ⟨x, hx, hy, e⟩
  · exact ⟨x, hx, hy, e⟩

/-! ### What the first ball tells -/

theorem less_right {a e b : Int} (h : less a e b = true) : (a : K) * 2 ^ e < (b : K) := by
  unfold less at h
  split at h
  · next p =>
    have h := lt_cast (K := K) (of_decide_eq_true h)
    rw [Ring.intCast_mul, cast_pow] at h
    have : e = ((e.toNat : Nat) : Int) := by omega
    rw [this, Field.zpow_natCast]; exact h
  · next p =>
    have h := lt_cast (K := K) (of_decide_eq_true h)
    rw [Ring.intCast_mul, cast_pow] at h
    have q := zpow_pos (K := K) e
    have one : (2 : K) ^ e * 2 ^ (-e).toNat = 1 := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, show e + (((-e).toNat : Nat) : Int) = 0 by omega, Field.zpow_zero]
    generalize (2 : K) ^ e = E at *
    generalize (2 : K) ^ (-e).toNat = P at *
    have := OrderedRing.mul_pos (show 0 < (b : K) * P - (a : K) by grind) q
    have same : ((b : K) * P - (a : K)) * E = (b : K) * (E * P) - (a : K) * E := by grind
    rw [same, one] at this
    grind

/-- The answer is right for a number x with the bounds n / d and m / c. -/
def RightFor (x : K) (n : Int) (d : Nat) (m : Int) (c : Nat) (a : Offer) : Prop :=
  (a.left = true → x * ((c : Int) : K) < (m : K)) ∧ (a.right = true → (n : K) < x * ((d : Int) : K)) ∧ (a.left = true ∨ a.right = true)

theorem tells_right {v : Nat → K} {t : Made} {x : K} (hx : Stands v t x) {n m : Int} {d c : Nat} (hd : 0 < d) (hc : 0 < c) {a : Offer}
    (h : tells t n d m c = some a) : RightFor x n d m c a := by
  have pd := pos_cast (K := K) hd
  have pc := pos_cast (K := K) hc
  have pick : ∀ {l r : Bool}, (if (l || r) = true then some (Offer.mk l r) else none) = some a → a = ⟨l, r⟩ ∧ (l = true ∨ r = true) := by
    intro l r h
    split at h
    · next k => cases h; exact ⟨rfl, by simpa using k⟩
    · cases h
  unfold tells at h
  dsimp only at h
  split at h
  · next p q =>
    obtain ⟨rfl, o⟩ := pick h
    obtain ⟨hq, e⟩ := hx
    have pq := pos_cast (K := K) hq
    refine ⟨fun l => ?_, fun l => ?_, o⟩
    · have l := lt_cast (K := K) (of_decide_eq_true l)
      simp only [Ring.intCast_mul] at l
      rw [← e] at l
      apply Classical.byContradiction
      intro k
      have := OrderedRing.mul_nonneg (show 0 ≤ x * ((c : Int) : K) - (m : K) by grind) (Std.le_of_lt pq)
      grind
    · have l := lt_cast (K := K) (of_decide_eq_true l)
      simp only [Ring.intCast_mul] at l
      rw [← e] at l
      apply Classical.byContradiction
      intro k
      have := OrderedRing.mul_nonneg (show 0 ≤ (n : K) - x * ((d : Int) : K) by grind) (Std.le_of_lt pq)
      grind
  · split at h
    · next b hb =>
      obtain ⟨rfl, o⟩ := pick h
      obtain ⟨lo, hi⟩ := first_sound hx hb
      refine ⟨fun l => ?_, fun l => ?_, o⟩
      · have l := less_right (K := K) l
        rw [Ring.intCast_mul] at l
        have := OrderedRing.mul_le_mul_of_nonneg_right hi (Std.le_of_lt pc)
        grind
      · have l := less_right (K := K) l
        rw [Ring.intCast_neg, Ring.intCast_mul, Ring.intCast_neg] at l
        have := OrderedRing.mul_le_mul_of_nonneg_right lo (Std.le_of_lt pd)
        grind
    · cases h

/-! ### Both together -/

/-- A test of `creal`: how the number is made, and the bounds. -/
structure Test where
  number : Made
  n : Int
  d : Nat
  m : Int
  c : Nat
  hd : 0 < d
  hc : 0 < c

def Test.seen (q : Test) : Option Offer := tells q.number q.n q.d q.m q.c
def Test.Right (v : Nat → K) (q : Test) (a : Offer) : Prop := ∀ x, Stands v q.number x → RightFor x q.n q.d q.m q.c a

/-- **A goal with rtest gives one number**, and one that it gives with right answers, if what the first ball tells is taken at once and
only the other tests are written down. `offers`: what a run may find for a test, with any number of bits; that this is right is
`reach_sound` and `rtest_sound`. -/
theorem creal_one {X : Type} {v : Nat → K} {offers : Test → Offer → Prop} (ho : ∀ q a, offers q a → q.Right v a) {G : Goal Test Offer X}
    {s : State Test Offer X} (h : Reach Test.seen offers G s) {n : Nat} {x : X} (hx : s.at_ ⟨n, .done x⟩) :
    Gives (Test.Right v) G x ∧ ∀ m y, s.at_ ⟨m, .done y⟩ → y = x :=
  ⟨run_right (fun q _ e _ hy => tells_right hy q.hd q.hc e) ho h hx, fun _ _ hy => (runs_agree h hy hx).1⟩
end

/-! ### Not empty words -/

/-- 1/3 + 1/3 - 2/3 is known to be below 1/4 and above -1/4 without a run, and nothing is told where the bounds are 0 and 2^-80. -/
def nothing : Made := .two .sub (.two .add (.frac 1 3) (.frac 1 3)) (.frac 2 3)
example : tells nothing (-1) 4 1 4 = some ⟨true, true⟩ := by decide +kernel
example : tells nothing 0 1 1 (2 ^ 80) = none := by decide +kernel
/-- exp (log 2) - 2 is known to be small without a run. -/
example : tells (.two .sub (.fn .exp (.fn .log (.frac 2 1))) (.frac 2 1)) (-1) (2 ^ 50) 1 (2 ^ 50) = some ⟨true, true⟩ := by decide +kernel
/-- And constants are computed: this is 0, exactly, but it stays a formula, for 1 / (1/3 - 1/3) has to stay unknown. -/
example : make .add (.frac 1 3) (.frac 1 6) = .frac 1 2 := by rfl

end Edoxa.Tests
