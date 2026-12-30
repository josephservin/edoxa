/-
Numbers given by a cut (PLAN.md), as a program of the amended LRT (Lrt.lean). `cutP s` asks the test s, a function of two real numbers
P < Q which says whether x < Q or P < x, for P = -1/4 and Q = 1/4, and keeps 5/8 of [-1, 1]; the rest is a cut again.

* `cut_right`      if s always ends and is right about x, a number in [-1, 1], then `cutP s` is x: there is an answer for every ε, and x is
                   in all answers. s may answer as it likes where both answers are right
* `between_right`  rtest with real bounds U < V: it ends, and is right
* `inverse_right`  for a program F that computes f, rising or falling, `inverseP F y` is the x in [-1, 1] with f x = y

`Num ρ t x`: t is the number x, at every address. It follows for expressions of continuous operations (`num_op`).

Assumed: σ is honest, that is the choice of some strategy; there is no `limit` (its bound is answered for by the programmer); and that
(5/8)^n becomes as small as one likes in K (`Small`), as in the rational and the real numbers. Not shown: that there is an x with f x = y; and the fast version in
lib/creals.edoxa, which guesses: its steps rest on the same tests, but choose other bounds.
-/
import EdoxaProofs.LrtComplete
namespace Edoxa.Lrt
open Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
set_option linter.unusedSectionVars false
variable {σ : Choice K}

/-! ### Being a number -/

variable (σ) in
/-- t is the number x: it can be asked for as exactly as one likes, and the answers hold x. -/
def Is (p : Addr) (ρ : Env K) (t : Term K) (x : K) : Prop := ∀ ε, 0 < ε → ∃ J, Ask False σ ε p ρ t J ∧ J.Has x
variable (σ) in
def Num (ρ : Env K) (t : Term K) (x : K) : Prop := ∀ p, Is σ p ρ t x

/-- Then all answers hold x, for they have a number in common with those that do. -/
theorem is_all {p ρ t x} (h : Is σ p ρ t x) {ε J} (a : Ask False σ ε p ρ t J) : J.Has x := by
  have near : ∀ δ, 0 < δ → J.lo - δ ≤ x ∧ x ≤ J.hi + δ := by
    intro δ d
    obtain ⟨I, b, hx⟩ := h δ d
    obtain ⟨y, hy⟩ := common (fun h => h) [I, J] (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨_, b⟩
      · exact ⟨_, a⟩)
    have h1 := hy I (by simp)
    have h2 := hy J (by simp)
    have w := (ask_width b).2
    simp only [Ival.Has] at *
    constructor <;> grind
  constructor
  · by_cases o : J.lo ≤ x
    · exact o
    · have := (near ((J.lo - x) / 2) (by grind)).1; grind
  · by_cases o : x ≤ J.hi
    · exact o
    · have := (near ((x - J.hi) / 2) (by grind)).2; grind

theorem is_head {p ρ t p' ρ' t' x} (h : Head False σ p ρ t p' ρ' t') (n : Is σ p' ρ' t' x) : Is σ p ρ t x :=
  fun ε e => (n ε e).imp fun _ ⟨a, hx⟩ => ⟨.head h a, hx⟩
theorem num_rat {ρ : Env K} {q : K} : Num σ ρ (.rat q) q := fun _ _ e => ⟨_, .rat (by grind), by constructor <;> grind⟩
theorem num_zero {ρ ρ' : Env K} {t x} (h : Num σ ρ t x) : Num σ (.name t ρ ρ') (.var 0) x := fun _ => is_head (.var .name) (h _)
theorem ask_next {ρ ρ' : Env K} {t u i δ p J} : Ask False σ δ p ρ' u J → u = .var i → Ask False σ δ p (.name t ρ ρ') (.var (i + 1)) J
  | .head (.var h) a, e => by cases e; exact .head (.var (.nextName h)) a
  | .head (.app _) _, e => by cases e
  | .head (.fix _) _, e => by cases e
  | .head (.iteTrue _) _, e => by cases e
  | .head (.iteFalse _) _, e => by cases e
  | .head .share _, e => by cases e
  | .kept a o, e => .kept (ask_next a e) o
  | .rat _, e => by cases e
  | .known _ _, e => by cases e
  | .cons _ _ _, e => by cases e
  | .tail _ _ _, e => by cases e
  | .op _ _ _ _, e => by cases e
  | .limit _ _ _, e => by cases e
theorem num_next {ρ ρ' : Env K} {t i x} (h : Num σ ρ' (.var i) x) : Num σ (.name t ρ ρ') (.var (i + 1)) x :=
  fun p ε e => (h p ε e).imp fun _ ⟨a, hx⟩ => ⟨ask_next a rfl, hx⟩

/-- f has narrow results around (x, y). -/
def ContinuousAt (f : K → K → K) (x y : K) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ I J : Ival K, I.Has x → J.Has y → I.hi - I.lo ≤ δ → J.hi - J.lo ≤ δ →
    ∃ M : Ival K, (∀ x y, I.Has x → J.Has y → M.Has (f x y)) ∧ M.hi - M.lo ≤ ε
theorem continuous_at {f : K → K → K} (h : Continuous f) (x y : K) : ContinuousAt f x y := by
  intro ε e
  obtain ⟨δ, d, h⟩ := h ⟨x, x⟩ ⟨y, y⟩ ε e
  exact ⟨δ, d, fun I J hx hy => h I J ⟨x, ⟨by grind, by grind⟩, hx⟩ ⟨y, ⟨by grind, by grind⟩, hy⟩⟩

theorem num_op {ρ : Env K} {f t u x y} (hf : ContinuousAt f x y) (ht : Num σ ρ t x) (hu : Num σ ρ u y) : Num σ ρ (.op f t u) (f x y) := by
  intro p ε e
  obtain ⟨δ, d, h⟩ := hf ε e
  obtain ⟨I, a, hx⟩ := ht (0 :: p) δ d
  obtain ⟨J, b, hy⟩ := hu (1 :: p) δ d
  obtain ⟨M, m, w⟩ := h I J hx hy (ask_width a).2 (ask_width b).2
  exact ⟨M, .op a b m w, m _ _ hx hy⟩

/-- A test of a number ends, and is right. -/
theorem num_test (hσ : Honest False σ) {p ρ l r t x} (lr : l < r) (h : Is σ (0 :: p) ρ t x) :
    ∃ c, Eval False σ p ρ (.rtest l r t) (.bool c) ∧ (c = true → x < r) ∧ (c = false → l < x) := by
  obtain ⟨J, a, _⟩ := h ((r - l) / 2) (by grind)
  have e := test_ends hσ a (show (r - l) / 2 < r - l by grind)
  refine ⟨_, e, fun c => ?_, fun c => ?_⟩
  · rw [c] at e
    cases e with
    | head h _ => cases h
    | left a o _ => have := (is_all h a).2; grind
  · rw [c] at e
    cases e with
    | head h _ => cases h
    | right a o _ => have := (is_all h a).1; grind

/-! ### Tests that are programs -/

variable (σ) in
/-- s is a function of two numbers P < Q in [-1, 1] that always ends: true only if x < Q, false only if P < x. -/
def IsSide (ρ : Env K) (s : Term K) (x : K) : Prop :=
  ∀ q, ∃ b1 ρ1, Eval False σ q ρ s (.fn b1 ρ1) ∧ ∀ q u ρu, ∃ b2 ρ2, Eval False σ q (.name u ρu ρ1) b1 (.fn b2 ρ2) ∧
    ∀ q v ρv P Q, Num σ ρu u P → Num σ ρv v Q → -1 ≤ P → P < Q → Q ≤ 1 →
      ∃ c, Eval False σ q (.name v ρv ρ2) b2 (.bool c) ∧ (c = true → x < Q) ∧ (c = false → P < x)

theorem ask_side {ρ : Env K} {s u v x P Q} (h : IsSide σ ρ s x) (hu : Num σ ρ u P) (hv : Num σ ρ v Q) (h1 : -1 ≤ P) (h2 : P < Q) (h3 : Q ≤ 1)
    (p : Addr) : ∃ c, Eval False σ p ρ (.app (.app s u) v) (.bool c) ∧ (c = true → x < Q) ∧ (c = false → P < x) := by
  obtain ⟨b1, ρ1, e1, h⟩ := h (0 :: 0 :: p)
  obtain ⟨b2, ρ2, e2, h⟩ := h (1 :: 0 :: p) u ρ
  obtain ⟨c, e3, h⟩ := h (1 :: p) v ρ P Q hu hv h1 h2 h3
  exact ⟨c, .head (.app (.head (.app e1) e2)) e3, h⟩
theorem side_zero {ρ ρ' : Env K} {s x} (h : IsSide σ ρ s x) : IsSide σ (.name s ρ ρ') (.var 0) x := by
  intro q
  obtain ⟨b1, ρ1, e, h⟩ := h (0 :: q)
  exact ⟨b1, ρ1, .head (.var .name) e, h⟩
theorem side_two {ρ ρ' ρ1 ρ2 : Env K} {s t1 t2 x} (h : IsSide σ ρ s x) :
    IsSide σ (.name t1 ρ1 (.name t2 ρ2 (.name s ρ ρ'))) (.var 2) x := by
  intro q
  obtain ⟨b1, ρ1, e, h⟩ := h (0 :: q)
  exact ⟨b1, ρ1, .head (.var (.nextName (.nextName .name))) e, h⟩

/-! ### The cut -/

/-- 5/8 t + m -/
def shrunk (m : K) (t : Term K) : Term K := .op (fun x _ => 5 / 8 * x + m) t (.rat 0)
/-- The test for the rest: s for 5/8 P + m and 5/8 Q + m, where s is the variable 0. -/
def restOf (m : K) : Term K := .lam (.lam (.app (.app (.var 2) (shrunk m (.var 1))) (shrunk m (.var 0))))
/-- With s as variable 0 and `cutP` as variable 1. -/
def cutBody : Term K :=
  .ite (.app (.app (.var 0) (.rat (-1 / 4))) (.rat (1 / 4)))
    (.cons (-1) (1 / 4) (.app (.var 1) (restOf (-3 / 8)))) (.cons (-1 / 4) 1 (.app (.var 1) (restOf (3 / 8))))
def cutP : Term K := .fix (.lam (.lam cutBody))

theorem shrunk_num {ρ : Env K} {t x} (m : K) (h : Num σ ρ t x) : Num σ ρ (shrunk m t) (5 / 8 * x + m) := by
  refine num_op (f := fun x _ => 5 / 8 * x + m) (y := 0) ?_ h num_rat
  intro ε e
  refine ⟨ε, e, fun I J _ _ i _ => ⟨⟨5 / 8 * I.lo + m, 5 / 8 * I.hi + m⟩, ?_, by grind⟩⟩
  intro x y hx _
  simp only [Ival.Has] at *
  constructor <;> grind

theorem rest_side {ρ ρ' : Env K} {s x y m} (h : IsSide σ ρ s x) (hm : -3 / 8 ≤ m ∧ m ≤ 3 / 8) (hy : x = 5 / 8 * y + m) :
    IsSide σ (.name s ρ ρ') (restOf m) y := by
  intro q
  refine ⟨_, _, .lam, fun q u ρu => ⟨_, _, .lam, fun q v ρv P Q hu hv h1 h2 h3 => ?_⟩⟩
  have n1 : Num σ (.name v ρv (.name u ρu (.name s ρ ρ'))) (.var 1) P := fun p => is_head (.var (.nextName .name)) (hu _)
  obtain ⟨c, e, l, r⟩ := ask_side (side_two h) (shrunk_num m n1) (shrunk_num m (num_zero hv)) (by grind) (by grind) (by grind) q
  exact ⟨c, e, fun hc => by have := l hc; grind, fun hc => by have := r hc; grind⟩

theorem cons_back {a b x y : K} (h : -1 ≤ y ∧ y ≤ 1) (e : 2 * x = (b - a) * y + a + b) : consOf a b y = x := by
  have : cut y = y := by unfold cut; grind
  unfold consOf; rw [this]; grind

theorem cut_steps (n : Nat) : ∀ {ρ ρ0 : Env K} {s x} (p : Addr) (ε : K), IsSide σ ρ s x → -1 ≤ x → x ≤ 1 → 2 * (5 / 8) ^ n ≤ ε →
    ∃ J, Ask False σ ε p (.name s ρ (.name cutP ρ0 ρ0)) cutBody J ∧ J.Has x := by
  induction n with
  | zero =>
    intro ρ ρ0 s x p ε h h1 h2 e
    have e : 2 ≤ ε := by grind
    obtain ⟨c, t, l, r⟩ := ask_side (side_zero (ρ' := .name cutP ρ0 ρ0) h) (num_rat (q := -1 / 4)) (num_rat (q := 1 / 4))
      (by grind) (by grind) (by grind) (0 :: p)
    cases c with
    | true => exact ⟨_, .head (.iteTrue t) (.known (by grind) (by grind)), by have := l rfl; constructor <;> grind⟩
    | false => exact ⟨_, .head (.iteFalse t) (.known (by grind) (by grind)), by have := r rfl; constructor <;> grind⟩
  | succ n ih =>
    intro ρ ρ0 s x p ε h h1 h2 e
    have pw : (5 / 8 : K) ^ (n + 1) = 5 / 8 * (5 / 8) ^ n := by grind
    obtain ⟨c, t, l, r⟩ := ask_side (side_zero (ρ' := .name cutP ρ0 ρ0) h) (num_rat (q := -1 / 4)) (num_rat (q := 1 / 4))
      (by grind) (by grind) (by grind) (0 :: p)
    have again : ∀ {q m}, Head False σ q (.name s ρ (.name cutP ρ0 ρ0)) (.app (.var 1) (restOf m)) (1 :: q)
        (.name (restOf m) (.name s ρ (.name cutP ρ0 ρ0)) (.name cutP ρ0 ρ0)) cutBody :=
      .app (.head (.var (.nextName .name)) (.head (.fix .lam) .lam))
    cases c with
    | true =>
      have := l rfl
      obtain ⟨J, a, hJ⟩ := ih (ρ0 := ρ0) (1 :: 0 :: 1 :: p) (2 * (5 / 8) ^ n)
        (rest_side (ρ' := .name cutP ρ0 ρ0) (y := (x + 3 / 8) * (8 / 5)) (m := -3 / 8) h (by grind) (by grind)) (by grind) (by grind) (by grind)
      refine ⟨_, .head (.iteTrue t) (cons_bits (by grind) (by grind) (.head again a)), ?_⟩
      have b := has_map (f := consOf (-1) (1 / 4)) (fun _ _ => cons_mono (by grind)) hJ
      rwa [cons_back (x := x) (by grind) (by grind)] at b
    | false =>
      have := r rfl
      obtain ⟨J, a, hJ⟩ := ih (ρ0 := ρ0) (1 :: 0 :: 2 :: p) (2 * (5 / 8) ^ n)
        (rest_side (ρ' := .name cutP ρ0 ρ0) (y := (x - 3 / 8) * (8 / 5)) (m := 3 / 8) h (by grind) (by grind)) (by grind) (by grind) (by grind)
      refine ⟨_, .head (.iteFalse t) (cons_bits (by grind) (by grind) (.head again a)), ?_⟩
      have b := has_map (f := consOf (-1 / 4) 1) (fun _ _ => cons_mono (by grind)) hJ
      rwa [cons_back (x := x) (by grind) (by grind)] at b

/-- (5/8)^n becomes as small as one likes. -/
def Small (K : Type) [Field K] [LE K] [LT K] : Prop := ∀ ε : K, 0 < ε → ∃ n : Nat, 2 * (5 / 8) ^ n ≤ ε

/-- **The cut is x**, if its test always ends and is right about x. -/
theorem cut_right (hK : Small K) {ρ : Env K} {s x} (h : IsSide σ ρ s x) (h1 : -1 ≤ x) (h2 : x ≤ 1) : Num σ ρ (.app cutP s) x := by
  intro p ε e
  obtain ⟨n, hn⟩ := hK ε e
  obtain ⟨J, a, hJ⟩ := cut_steps n (ρ0 := ρ) (1 :: p) ε h h1 h2 hn
  exact ⟨J, .head (.app (.head (.fix .lam) .lam)) a, hJ⟩

/-! ### Division, and tests with real bounds -/

theorem sub_continuous : Continuous (fun x y : K => x - y) := by
  intro _ _ ε e
  refine ⟨ε / 2, by grind, fun I J _ _ i j => ⟨⟨I.lo - J.hi, I.hi - J.lo⟩, ?_, by grind⟩⟩
  intro x y hx hy
  simp only [Ival.Has] at *
  grind

theorem inv_above {b ε : K} (hb : 0 < b) (e : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ J : Ival K, J.Has b → J.hi - J.lo ≤ δ →
    0 < J.lo ∧ ∃ M : Ival K, (∀ y, J.Has y → M.Has (1 / y)) ∧ M.hi - M.lo ≤ ε := by
  have bb := OrderedRing.mul_pos hb hb
  have d0 := OrderedRing.mul_pos e bb
  obtain ⟨δ, d, d1, d2⟩ : ∃ δ : K, 0 < δ ∧ δ ≤ b / 2 ∧ δ ≤ ε * (b * b) / 4 := by
    by_cases o : b / 2 ≤ ε * (b * b) / 4
    · exact ⟨b / 2, by grind, by grind, o⟩
    · exact ⟨ε * (b * b) / 4, by grind, by grind, by grind⟩
  refine ⟨δ, d, fun J hb' w => ?_⟩
  simp only [Ival.Has] at hb'
  have l : b / 2 ≤ J.lo := by grind
  have l0 : 0 < J.lo := by grind
  have anti : ∀ {u v : K}, 0 < u → u ≤ v → 1 / v ≤ 1 / u := by
    intro u v hu h
    have hv : 0 < v := by grind
    refine Ball.le_of_mul (OrderedRing.mul_pos hu hv) ?_
    have : u ≠ 0 := by grind
    have : v ≠ 0 := by grind
    have e1 : 1 / v * (u * v) = u := by grind
    have e2 : 1 / u * (u * v) = v := by grind
    rw [e1, e2]; exact h
  refine ⟨l0, ⟨1 / J.hi, 1 / J.lo⟩, fun y hy => ⟨anti (by grind [Ival.Has]) hy.2, anti l0 hy.1⟩, ?_⟩
  have h0 : 0 < J.hi := by grind
  have p := OrderedRing.mul_pos l0 h0
  refine Ball.le_of_mul p ?_
  have : J.lo ≠ 0 := by grind
  have : J.hi ≠ 0 := by grind
  have e1 : (1 / J.lo - 1 / J.hi) * (J.lo * J.hi) = J.hi - J.lo := by grind
  dsimp only
  rw [e1]
  have q1 := mul_mono (show 0 ≤ b / 2 by grind) l
  have q2 := mul_mono (show 0 ≤ J.lo by grind) (show b / 2 ≤ J.hi by grind)
  have q3 : b * b / 4 ≤ J.lo * J.hi := by grind
  have := mul_mono (show 0 ≤ ε by grind) q3
  grind

theorem inv_near {b ε : K} (hb : b ≠ 0) (e : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ J : Ival K, J.Has b → J.hi - J.lo ≤ δ →
    ∃ M : Ival K, (∀ y, J.Has y → M.Has (1 / y)) ∧ M.hi - M.lo ≤ ε := by
  by_cases o : 0 < b
  · obtain ⟨δ, d, h⟩ := inv_above o e
    exact ⟨δ, d, fun J hb w => (h J hb w).2⟩
  · obtain ⟨δ, d, h⟩ := inv_above (show 0 < -b by grind) e
    refine ⟨δ, d, fun J hb w => ?_⟩
    simp only [Ival.Has] at hb
    obtain ⟨l0, M, m, w⟩ := h ⟨-J.hi, -J.lo⟩ (by constructor <;> grind) (by grind)
    refine ⟨⟨-M.hi, -M.lo⟩, fun y hy => ?_, by grind⟩
    simp only [Ival.Has] at hy m
    have := m (-y) (by constructor <;> grind)
    have n0 : y ≠ 0 := by grind
    have e1 : 1 / -y = -(1 / y) := by grind
    rw [e1] at this
    constructor <;> grind

theorem div_continuous (a : K) {b : K} (hb : b ≠ 0) : ContinuousAt (fun x y : K => x / y) a b := by
  intro ε e
  obtain ⟨δ, d, h⟩ := continuous_at mul_continuous a (1 / b) ε e
  obtain ⟨δ', d', h'⟩ := inv_near hb d
  obtain ⟨δ₀, p, p1, p2⟩ : ∃ δ₀ : K, 0 < δ₀ ∧ δ₀ ≤ δ ∧ δ₀ ≤ δ' := by
    by_cases o : δ ≤ δ'
    · exact ⟨δ, d, by grind, o⟩
    · exact ⟨δ', d', by grind, by grind⟩
  refine ⟨δ₀, p, fun I J hx hy i j => ?_⟩
  obtain ⟨N, n, w⟩ := h' J hy (by grind)
  obtain ⟨M, m, w'⟩ := h I N hx (n b hy) (by grind) w
  refine ⟨M, fun x y hx hy => ?_, w'⟩
  have := m x (1 / y) hx (n y hy)
  have e1 : x / y = x * (1 / y) := by grind
  dsimp only at *
  rw [e1]; exact this

/-- rtest_between u v x of the library: rtest 1/4 3/4 ((x - u) / (v - u)) -/
def between (u v x : Term K) : Term K :=
  .rtest (1 / 4) (3 / 4) (.op (fun x y => x / y) (.op (fun x y => x - y) x u) (.op (fun x y => x - y) v u))

theorem scaled_test {T U V X : K} (d : V - U ≠ 0) (e : T = (X - U) / (V - U)) : X - U = T * (V - U) := by grind

/-- It ends, and is right: true only if X is on the side of U as seen from V, false only if it is on the side of V as seen from U. -/
theorem between_right (hσ : Honest False σ) {ρ : Env K} {u v x U V X} (hu : Num σ ρ u U) (hv : Num σ ρ v V) (hx : Num σ ρ x X) (ne : V - U ≠ 0)
    (p : Addr) : ∃ c, Eval False σ p ρ (between u v x) (.bool c) ∧
      (c = true → (U < V → X < V) ∧ (V < U → V < X)) ∧ (c = false → (U < V → U < X) ∧ (V < U → X < U)) := by
  have n := num_op (div_continuous (X - U) ne) (num_op (continuous_at sub_continuous _ _) hx hu) (num_op (continuous_at sub_continuous _ _) hv hu)
  obtain ⟨c, t, l, r⟩ := num_test hσ (l := 1 / 4) (r := 3 / 4) (by grind) (n (0 :: p))
  refine ⟨c, t, fun hc => ?_, fun hc => ?_⟩
  · have h := l hc
    have s := scaled_test ne rfl (X := X)
    generalize (X - U) / (V - U) = T at h s
    refine ⟨fun o => ?_, fun o => ?_⟩
    · have := mul_mono (show 0 ≤ V - U by grind) (Std.le_of_lt h); grind
    · have := mul_mono (show 0 ≤ U - V by grind) (Std.le_of_lt h); grind
  · have h := r hc
    have s := scaled_test ne rfl (X := X)
    generalize (X - U) / (V - U) = T at h s
    refine ⟨fun o => ?_, fun o => ?_⟩
    · have := mul_mono (show 0 ≤ V - U by grind) (Std.le_of_lt h); grind
    · have := mul_mono (show 0 ≤ U - V by grind) (Std.le_of_lt h); grind

/-! ### Inverse functions -/

variable (σ) in
/-- The program F computes f on [-1, 1]. -/
def IsFun (ρ : Env K) (F : Term K) (f : K → K) : Prop :=
  ∀ q, ∃ b ρ1, Eval False σ q ρ F (.fn b ρ1) ∧ ∀ u ρu P, Num σ ρu u P → -1 ≤ P → P ≤ 1 → Num σ (.name u ρu ρ1) b (f P)

theorem fun_app {ρ : Env K} {F u f P} (h : IsFun σ ρ F f) (hu : Num σ ρ u P) (h1 : -1 ≤ P) (h2 : P ≤ 1) : Num σ ρ (.app F u) (f P) := by
  intro p
  obtain ⟨b, ρ1, e, h⟩ := h (0 :: p)
  exact is_head (.app e) (h u ρ P hu h1 h2 _)

/-- f always rises on [-1, 1], or always falls. -/
def Rises (f : K → K) : Prop := ∀ x y, -1 ≤ x → x < y → y ≤ 1 → f x < f y
def Falls (f : K → K) : Prop := ∀ x y, -1 ≤ x → x < y → y ≤ 1 → f y < f x

/-- lam F. lam y. cutP (lam P. lam Q. between (F P) (F Q) y) -/
def inverseP : Term K :=
  .lam (.lam (.app cutP (.lam (.lam (between (.app (.var 3) (.var 1)) (.app (.var 3) (.var 0)) (.var 2))))))

/-- **The inverse function**: for a program F of a rising or falling function f, and a program y of the number f x, `inverseP F y` is x. -/
theorem inverse_right (hK : Small K) (hσ : Honest False σ) {ρ : Env K} {F y f x} (hF : IsFun σ ρ F f) (mono : Rises f ∨ Falls f)
    (h1 : -1 ≤ x) (h2 : x ≤ 1) (hy : Num σ ρ y (f x)) : Num σ ρ (.app (.app inverseP F) y) x := by
  intro p
  refine is_head (.app (.head (.app .lam) .lam)) (cut_right hK (fun q => ⟨_, _, .lam, fun q u ρu => ⟨_, _, .lam, fun q v ρv P Q hu hv hP hPQ hQ => ?_⟩⟩) h1 h2 _)
  have n1 : Num σ (.name v ρv (.name u ρu (.name y ρ (.name F ρ ρ)))) (.var 1) P := num_next (num_zero hu)
  have n2 : Num σ (.name v ρv (.name u ρu (.name y ρ (.name F ρ ρ)))) (.var 2) (f x) := num_next (num_next (num_zero hy))
  have n3 : IsFun σ (.name v ρv (.name u ρu (.name y ρ (.name F ρ ρ)))) (.var 3) f := by
    intro q
    obtain ⟨b, ρ1, e, h⟩ := hF (0 :: q)
    exact ⟨b, ρ1, .head (.var (.nextName (.nextName (.nextName .name)))) e, h⟩
  have a := fun_app n3 n1 hP (by grind)
  have b := fun_app n3 (num_zero hv) (by grind) hQ
  rcases mono with m | m
  · have o := m P Q hP hPQ hQ
    obtain ⟨c, e, l, r⟩ := between_right hσ a b n2 (by grind) q
    refine ⟨c, e, fun hc => ?_, fun hc => ?_⟩
    · have := (l hc).1 o
      by_cases k : x < Q
      · exact k
      · have := m Q x (by grind); grind
    · have := (r hc).1 o
      by_cases k : P < x
      · exact k
      · have := m x P h1; grind
  · have o := m P Q hP hPQ hQ
    obtain ⟨c, e, l, r⟩ := between_right hσ a b n2 (by grind) q
    refine ⟨c, e, fun hc => ?_, fun hc => ?_⟩
    · have := (l hc).2 o
      by_cases k : x < Q
      · exact k
      · have := m Q x (by grind); grind
    · have := (r hc).2 o
      by_cases k : P < x
      · exact k
      · have := m x P h1; grind
end

/-! ### An example -/

/-- The rational numbers have what is assumed of K. -/
theorem small_rat : Small Rat := by
  intro ε e
  obtain ⟨n, h⟩ := small (show (0 : Rat) < ε / 2 by grind)
  refine ⟨2 * n, ?_⟩
  have : ∀ n : Nat, (5 / 8 : Rat) ^ (2 * n) ≤ half n ∧ (0 : Rat) ≤ (5 / 8) ^ (2 * n) := by
    intro n
    induction n with
    | zero => unfold half; constructor <;> grind
    | succ n ih =>
      have e1 : (5 / 8 : Rat) ^ (2 * (n + 1)) = 25 / 64 * (5 / 8) ^ (2 * n) := by
        have : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [this]; grind
      have := half_succ (K := Rat) n
      constructor <;> grind
  have := (this n).1
  grind

/-- lam x. x * x * x -/
def cube : Term Rat := .lam (.op (fun x y => x * y) (.op (fun x y => x * y) (.var 0) (.var 0)) (.var 0))
theorem cube_rises : Rises (fun x : Rat => x * x * x) := by
  intro x y _ h _
  have d : 0 < y - x := by grind
  have s1 := square_pos (y + x / 2)
  have s2 := square_pos x
  have pos : 0 < (y + x / 2) * (y + x / 2) + 3 / 4 * (x * x) := by
    by_cases o : x = 0
    · subst o; have := OrderedRing.mul_pos d d; grind
    · by_cases k : 0 < x
      · have := OrderedRing.mul_pos k k; grind
      · have := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  have := OrderedRing.mul_pos d pos
  grind
/-- The cube root of 1/8, found by tests alone, is 1/2: for each strategy, and within every ε. -/
theorem cube_root {σ : Choice Rat} (hσ : Honest False σ) {ε : Rat} (e : 0 < ε) :
    ∃ J, Ask False σ ε [] .nil (.app (.app inverseP cube) (.rat (1 / 8))) J ∧ J.Has (1 / 2) := by
  have hF : IsFun σ .nil cube (fun x : Rat => x * x * x) := fun q => ⟨_, _, .lam, fun u ρu P hu _ _ =>
    num_op (continuous_at mul_continuous _ _) (num_op (continuous_at mul_continuous _ _) (num_zero hu) (num_zero hu)) (num_zero hu)⟩
  have hy : Num σ (.nil : Env Rat) (.rat (1 / 8)) (1 / 2 * (1 / 2) * (1 / 2)) := by
    have : (1 / 2 * (1 / 2) * (1 / 2) : Rat) = 1 / 8 := by grind
    rw [this]; exact num_rat
  exact inverse_right small_rat hσ hF (.inl cube_rises) (by grind) (by grind) hy [] ε e

end Edoxa.Lrt
