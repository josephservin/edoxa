/-
`creal`: numbers as graphs, with slots that keep what was computed (runtime/nodes.cc, lib/creals.edoxa, and graph_known and
graph_approximate in lib/precise_reals.edoxa).

A node has an operation with other nodes as operands, and two slots: a ball with the number of bits p > 0 it was computed with
(proven), and one from a trial run, p < 0, which proves nothing. Any number of processes look into the slots, compute and store at
the same time, are stopped at any point, and empty slots when a request ends. So there is no order of the nodes here and no
loop: a `Step` is anything that one of them may do next, and what a trial run finds is *any* ball.

* `known_sound`     a slot gives a run with p > 0 bits no ball of a trial
* `reach_sound`     **whatever has happened, each ball that a run with p > 0 bits has in hand holds the number of its node**,
                    and no 0 was divided by on the way to it
* `request_sound`   the interval that `approximation` answers holds the number, and is no wider than Eps
* `request_ends`    the loop of a request ends, if each of its runs does
* `compare_sound`   `less`, `greater` and `near` of `compare_within` are true

Assumed: the numbers in the graph do not change (nodes are never changed); that `Op.fn` and `Op.leaf`, which stand for exp, log, sin,
cos, arctan, fractions, pi, limits and loops, are right (`Valued`; for limits this is `limit_sound`, for exp, log, sin, cos, arctan and pi
`exp_sound`, `log_sound`, `sin_sound`, `cos_sound`, `arctan_sound` and `pi_sound`, for continued fractions `Gosper.from_exact_sound`); and that loading and storing a
slot are atomic. Not shown: that each run ends, and that the runtime follows the steps; `Compare.lean` compares `known`, `keep` and
`empty` with it.
-/
import EdoxaProofs.Loop
namespace Edoxa.Ball
open Lean.Grind

/-! ### The slots -/

/-- INT64_MAX: the bits of a ball that is a point, which serves every run. -/
def exact : Int := 9223372036854775807

structure Node where
  proven : Option (Int × Ball) := none
  trial : Option (Int × Ball) := none
  deriving DecidableEq

/-- `Node::known`: with p bits or more; in a trial a point, or one with just this p. -/
def Node.known (n : Node) (p : Int) : Option Ball :=
  let fromTrial := match n.trial with
    | some (q, b) => if q = p then some b else none
    | none => none
  match n.proven with
  | some (q, b) => if (if 0 < p then p ≤ q else q = exact) then some b else fromTrial
  | none => fromTrial

def Node.store (n : Node) (p : Int) (b : Ball) : Node :=
  if 0 < p then { n with proven := some (p, b) } else { n with trial := some (p, b) }

/-- `edoxa_node_keep`: one that is at least as good stays. -/
def Node.keep (n : Node) (p : Int) (b : Ball) : Node := if (n.known p).isSome then n else n.store p b

/-- `Node::empty`: the ball of the trial, and with `all` the other one too, except a point. -/
def Node.empty (n : Node) (all : Bool) : Node :=
  { proven := match n.proven with
      | some (q, b) => if all ∧ q ≠ exact then none else some (q, b)
      | none => none
    trial := none }

/-! ### Graphs -/

/-- The operands are numbers of nodes. -/
inductive Op where
  | whole (n : Int)
  | neg (i : Nat)
  | abs (i : Nat)
  | add (i j : Nat)
  | sub (i j : Nat)
  | mul (i j : Nat)
  | div (i j : Nat)
  | min (i j : Nat)
  | max (i j : Nat)
  | sqrt (i : Nat)
  | fn (f : Int → Ball → Result Ball) (i : Nat)
  | leaf (f : Int → Result Ball)

def Op.uses : Op → Nat → Prop
  | .whole _, _ | .leaf _, _ => False
  | .neg i, k | .abs i, k | .sqrt i, k | .fn _ i, k => k = i
  | .add i j, k | .sub i j, k | .mul i j, k | .div i j, k | .min i j, k | .max i j, k => k = i ∨ k = j

/-- `by_formula`: the ball of a node from those of its operands, `β`. -/
def Op.run (β : Nat → Ball) (p : Int) : Op → Result Ball
  | .whole n => .ok (lit n)
  | .neg i => .ok (Ball.neg (β i))
  | .abs i => .ok (Ball.abs (β i))
  | .add i j => Ball.add (β i) (β j) p
  | .sub i j => Ball.sub (β i) (β j) p
  | .mul i j => Ball.mul (β i) (β j) p
  | .div i j => Ball.div (β i) (β j) p
  | .min i j => Ball.min (β i) (β j) p
  | .max i j => Ball.max (β i) (β j) p
  | .sqrt i => Ball.sqrt (β i) p
  | .fn f i => f p (β i)
  | .leaf f => f p

abbrev Graph := Nat → Op

/-- The slots, and the balls that some run with p bits has in hand for a node, from a slot or computed. -/
structure State where
  slots : Nat → Node
  hand : Int → Nat → Ball → Prop

def State.first : State := { slots := fun _ => {}, hand := fun _ _ _ => False }

def State.set (s : State) (i : Nat) (n : Node) : State := { s with slots := fun k => if k = i then n else s.slots k }
def State.take (s : State) (p : Int) (i : Nat) (b : Ball) : State :=
  { s with hand := fun q k c => s.hand q k c ∨ q = p ∧ k = i ∧ c = b }

/-- What one of the processes may do next. -/
inductive Step (g : Graph) : State → State → Prop where
  /-- it finds a ball in a slot -/
  | look {s p i b} : (s.slots i).known p = some b → Step g s (s.take p i b)
  /-- it computes a node from balls that it has for the operands -/
  | compute {s p i β b} : (∀ k, (g i).uses k → s.hand p k (β k)) → (g i).run β p = .ok b → Step g s (s.take p i b)
  /-- in a trial run, it finds anything -/
  | trial {s p i} (b) : p < 0 → Step g s (s.take p i b)
  /-- it stores a ball, whatever is there: the runtime may see an older state of the slot when it decides that its ball is better -/
  | store {s p i b} : p ≠ 0 → s.hand p i b → Step g s (s.set i ((s.slots i).store p b))
  /-- an int is a point: stored once for all runs, from a trial too -/
  | point {s i n} : g i = .whole n → Step g s (s.set i ((s.slots i).store exact (lit n)))
  /-- it empties a slot, at the end of a request -/
  | empty {s i} (all) : Step g s (s.set i ((s.slots i).empty all))

inductive Reach (g : Graph) : State → Prop where
  | first : Reach g .first
  | next {s t} : Reach g s → Step g s t → Reach g t

/-- `node_keep` does what the steps allow: it stores the ball, or nothing changes. -/
theorem keep_step (n : Node) (p : Int) (b : Ball) : n.keep p b = n.store p b ∨ n.keep p b = n := by
  unfold Node.keep; split
  · exact .inr rfl
  · exact .inl rfl

/-! ### What the balls hold -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- `v i` is the number of the node i. -/
def Valued (g : Graph) (v : Nat → K) : Prop := ∀ i, match g i with
  | .whole n => v i = (n : K)
  | .neg j => v i = -v j
  | .abs j => 0 ≤ v i ∧ (v i = v j ∨ v i = -v j)
  | .add j k => v i = v j + v k
  | .sub j k => v i = v j - v k
  | .mul j k => v i = v j * v k
  | .div j k => v i = v j / v k
  | .min j k => IsMin (v j) (v k) (v i)
  | .max j k => IsMax (v j) (v k) (v i)
  | .sqrt j => IsRoot (v j) (v i)
  | .fn f j => ∀ p b c, 0 < p → Holds (v j) b → f p b = .ok c → Holds (v i) c
  | .leaf f => ∀ p c, 0 < p → f p = .ok c → Holds (v i) c

/-- The node stands for a number: nothing below it is divided by 0. -/
inductive Defined (g : Graph) (v : Nat → K) : Nat → Prop where
  | mk {i} : (∀ k, (g i).uses k → Defined g v k) → (∀ j k, g i = .div j k → v k ≠ 0) → Defined g v i

/-- A slot is good: its proven ball holds the number, and its other one is from a trial. -/
def Good (g : Graph) (v : Nat → K) (i : Nat) (n : Node) : Prop :=
  (∀ q b, n.proven = some (q, b) → 0 < q ∧ Defined g v i ∧ Holds (v i) b) ∧ ∀ q b, n.trial = some (q, b) → q < 0

theorem known_sound {g : Graph} {v : Nat → K} {i : Nat} {n : Node} (h : Good g v i n) {p : Int} (hp : 0 < p) {b : Ball}
    (e : n.known p = some b) : Defined g v i ∧ Holds (v i) b := by
  have t : (match n.trial with | some (q, b) => if q = p then some b else none | none => none) = some b → False := by
    intro e
    split at e
    · next q c hc =>
      have := h.2 q c hc
      split at e
      · omega
      · cases e
    · cases e
  unfold Node.known at e
  dsimp only at e
  split at e
  · next q c hc =>
    by_cases pq : if 0 < p then p ≤ q else q = exact
    · rw [ite_eq_left pq] at e; cases e; exact (h.1 q _ hc).2
    · rw [ite_eq_right pq] at e; exact (t e).elim
  · exact (t e).elim

theorem run_sound {g : Graph} {v : Nat → K} (hv : Valued g v) {i : Nat} {β : Nat → Ball} {p : Int} (hp : 0 < p) {b : Ball}
    (h : ∀ k, (g i).uses k → Defined g v k ∧ Holds (v k) (β k)) (e : (g i).run β p = .ok b) : Defined g v i ∧ Holds (v i) b := by
  have vi := hv i
  have d : (∀ j k, g i = .div j k → v k ≠ 0) → Defined g v i := .mk fun k u => (h k u).1
  generalize g i = o at *
  cases o <;> simp only [Op.uses, Op.run] at h e vi
  case whole n => cases e; exact ⟨d (by intro _ _ c; cases c), by rw [vi]; exact lit_sound n⟩
  case neg j => cases e; exact ⟨d (by intro _ _ c; cases c), by rw [vi]; exact neg_sound (h j rfl).2⟩
  case abs j => cases e; exact ⟨d (by intro _ _ c; cases c), abs_sound (h j rfl).2 vi.1 vi.2⟩
  case add j k => exact ⟨d (by intro _ _ c; cases c), by rw [vi]; exact add_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 e⟩
  case sub j k => exact ⟨d (by intro _ _ c; cases c), by rw [vi]; exact sub_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 e⟩
  case mul j k => exact ⟨d (by intro _ _ c; cases c), by rw [vi]; exact mul_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 e⟩
  case div j k =>
    have s := div_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 e
    exact ⟨d (by intro _ _ c; cases c; exact s.1), by rw [vi]; exact s.2⟩
  case min j k => exact ⟨d (by intro _ _ c; cases c), min_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 vi e⟩
  case max j k => exact ⟨d (by intro _ _ c; cases c), max_sound (h j (.inl rfl)).2 (h k (.inr rfl)).2 vi e⟩
  case sqrt j => exact ⟨d (by intro _ _ c; cases c), sqrt_sound (h j rfl).2 vi e⟩
  case fn f j => exact ⟨d (by intro _ _ c; cases c), vi p _ _ hp (h j rfl).2 e⟩
  case leaf f => exact ⟨d (by intro _ _ c; cases c), vi p _ hp e⟩

/-- All slots are good, and so is what the runs have in hand. -/
def Sound (g : Graph) (v : Nat → K) (s : State) : Prop :=
  (∀ i, Good g v i (s.slots i)) ∧ ∀ p i b, 0 < p → s.hand p i b → Defined g v i ∧ Holds (v i) b

theorem set_sound {g : Graph} {v : Nat → K} {s : State} (h : Sound g v s) {i : Nat} {n : Node} (hn : Good g v i n) :
    Sound g v (s.set i n) := by
  refine ⟨fun k => ?_, h.2⟩
  unfold State.set
  dsimp only
  split
  · next e => subst e; exact hn
  · exact h.1 k

theorem take_sound {g : Graph} {v : Nat → K} {s : State} (h : Sound g v s) {p : Int} {i : Nat} {b : Ball}
    (hb : 0 < p → Defined g v i ∧ Holds (v i) b) : Sound g v (s.take p i b) := by
  refine ⟨h.1, fun q k c hq o => ?_⟩
  rcases o with o | ⟨rfl, rfl, rfl⟩
  · exact h.2 q k c hq o
  · exact hb hq

theorem store_good {g : Graph} {v : Nat → K} {i : Nat} {n : Node} (h : Good g v i n) {p : Int} (p0 : p ≠ 0) {b : Ball}
    (hb : 0 < p → Defined g v i ∧ Holds (v i) b) : Good g v i (n.store p b) := by
  unfold Node.store
  split
  · next hp => exact ⟨fun q c e => by cases e; exact ⟨hp, hb hp⟩, h.2⟩
  · next hp => exact ⟨h.1, fun q c e => by cases e; omega⟩

theorem empty_good {g : Graph} {v : Nat → K} {i : Nat} {n : Node} (h : Good g v i n) (all : Bool) : Good g v i (n.empty all) := by
  unfold Node.empty
  refine ⟨fun q b e => ?_, fun q b e => by cases e⟩
  dsimp only at e
  split at e
  · next q' b' hq =>
    split at e
    · cases e
    · cases e; exact h.1 _ _ hq
  · cases e

theorem step_sound {g : Graph} {v : Nat → K} (hv : Valued g v) {s t : State} (h : Sound g v s) (st : Step g s t) : Sound g v t := by
  cases st with
  | look e => exact take_sound h fun hp => known_sound (h.1 _) hp e
  | compute hb e => exact take_sound h fun hp => run_sound hv hp (fun k u => h.2 _ k _ hp (hb k u)) e
  | trial b hp => exact take_sound h fun hp' => by omega
  | store p0 hb => exact set_sound h (store_good (h.1 _) p0 fun hp => h.2 _ _ _ hp hb)
  | @point i n e =>
    refine set_sound h (store_good (h.1 _) (by decide) fun _ => ⟨.mk ?_ ?_, ?_⟩)
    · intro k u; rw [e] at u; exact u.elim
    · intro j k c; rw [e] at c; cases c
    · have := hv i; rw [e] at this; rw [this]; exact lit_sound n
  | empty all => exact set_sound h (empty_good (h.1 _) all)

theorem reach_sound {g : Graph} {v : Nat → K} (hv : Valued g v) {s : State} (h : Reach g s) : Sound g v s := by
  induction h with
  | first => exact ⟨fun i => ⟨fun q b e => (by cases e), fun q b e => (by cases e)⟩, fun p i b _ h => h.elim⟩
  | next _ st ih => exact step_sound hv ih st

/-! ### Requests -/

/-- `approximation`: `run p` is the ball for the node i with which the run with p bits ends, in some state that can be reached. The first
number of bits is any one, and the hints are any numbers. -/
theorem request_sound {g : Graph} {v : Nat → K} (hv : Valued g v) {i : Nat} {run : Int → Result Ball}
    (hr : ∀ p b, run p = .ok b → 0 < p ∧ ∃ s, Reach g s ∧ s.hand p i b)
    {trial : Option Int} {eps : Eps} {hint : Int → Int} {fuel : Nat} {start : Int} {a : Interval}
    (h : approxFrom run trial eps eps.unit hint fuel start none = .between a) :
    Defined g v i ∧ ((a.lo : K) * 2 ^ a.f ≤ v i ∧ v i ≤ (a.hi : K) * 2 ^ a.f) ∧
      ((a.hi : K) * 2 ^ a.f - (a.lo : K) * 2 ^ a.f) * ((eps.den : Int) : K) ≤ ((eps.num : Int) : K) := by
  have := approxFrom_sound (S := fun x => x = v i ∧ Defined g v i) (fun p b e => by
    obtain ⟨hp, s, r, hs⟩ := hr p b e
    have := (reach_sound hv r).2 p i b hp hs
    exact ⟨v i, ⟨rfl, this.1⟩, this.2⟩) _ _ _ h
  obtain ⟨w, x, ⟨rfl, d⟩, hx⟩ := this
  exact ⟨d, hx, within_width w⟩

/-- The rule of `sign_within` for an interval of X - Y that is no wider than `least`, half of Eps. -/
theorem compare_sound {x y lo hi least eps : K} (h1 : lo ≤ x - y) (h2 : x - y ≤ hi) :
    (hi < 0 → x < y) ∧ (0 < lo → y < x) ∧
      (¬hi < 0 → ¬0 < lo → hi - lo ≤ least → least ≤ eps → -eps ≤ x - y ∧ x - y ≤ eps) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> grind

end

theorem request_ends (run : Int → Result Ball) (trial : Option Int) {eps : Eps} (hint : Int → Int) (hn : 0 < eps.num) {start : Int} (h : 64 ≤ start) :
    approxFrom run trial eps eps.unit hint (most.toNat + 1) start none ≠ .unfinished := by
  rcases approxFrom_ends (run := run) (trial := trial) (hint := hint) hn (most.toNat + 1) start none h
    (by have : most = 1048576 := rfl; omega) (by intro _ _ e; cases e) with h | h
  · exact h
  · omega

/-! ### Not empty words: a graph, and a run in it -/

/-- 2 + 2, with the node 0 used twice. -/
def four : Graph := fun i => if i = 0 then .whole 2 else .add 0 0
def fourValue : Nat → Rat := fun i => if i = 0 then 2 else 4

theorem four_valued : Valued four fourValue := by
  intro i
  by_cases h : i = 0
  · subst h; simp only [four, fourValue]; exact (Ring.intCast_ofNat (α := Rat) 2).symm
  · simp only [four, fourValue, h, ite_false, ite_true]; grind

/-- A trial that has stored a wrong ball for the 2, and a run with 64 bits that finds 4 all the same. -/
example : ∃ s, Reach four s ∧ (s.slots 1).trial = some (-64, lit 7) ∧ s.hand 64 1 { m := 4, r := 0, e := 0 } := by
  have a := Reach.next (.first (g := four)) (.trial (i := 1) (lit 7) (show (-64 : Int) < 0 by decide))
  have b := Reach.next a (.store (p := -64) (i := 1) (b := lit 7) (by decide) (.inr ⟨rfl, rfl, rfl⟩))
  have c := Reach.next b (.compute (p := 64) (i := 0) (β := fun _ => lit 2) (b := lit 2) (by intro k u; exact u.elim) rfl)
  have d := Reach.next c (.compute (p := 64) (i := 1) (β := fun _ => lit 2) (b := { m := 4, r := 0, e := 0 })
    (by intro k u; have : k = 0 := by rcases u with u | u <;> exact u
        subst this; exact .inr ⟨rfl, rfl, rfl⟩) (by rfl))
  exact ⟨_, d, by decide, .inr ⟨rfl, rfl, rfl⟩⟩

end Edoxa.Ball
