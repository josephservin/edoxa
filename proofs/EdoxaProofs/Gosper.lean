/-
Real numbers without rounding (lib/exact_reals.edoxa), by Gosper's arithmetic on continued fractions, and `from_exact` of lib/precise_reals.edoxa.

A number is a machine: from a state it gives a step and the state of the rest. A value is a pair (n, d) of numbers, not both 0, up to a common
factor: n / d, or infinity if d = 0. So no step needs a division, and none a special case for infinity.

* `Right next x1 x2 s`   the machine is right for x1 / x2: each step says something true about it, and the rest is right for the rest, for ever
* `range_bounds`, `value_between`   a value lies between the least and the greatest corner
* `combine_right`   if two machines are right, that of `combine` is right for (a xy + b x + c y + e) / (a' xy + b' x + c' y + e'), unless this is 0/0
* `ratio_right`, `sqrt_right`   the steps of rationals and square roots are right
* `add_right`, `sub_right`, `mul_right`, `div_right`
* `enclose_sound`     what `enclose` answers holds the number, whatever the limit
* `from_exact_sound`  **if the steps of a number are right, and `from_exact` gives a ball, the number is in it**

Not proved are the steps of `exact_e`, `exact_pi`, `exact_arctan`, `exact_log` and `exact_exp`: that these continued fractions have the values they
are named after. For them `Right` is an assumption. Nor is it shown that a number ever gives a step that says something.
-/
import EdoxaProofs.Log
namespace Edoxa.Gosper
open Lean.Grind Edoxa.Ball

/-! ### The model -/

/-- `frac`. -/
structure Fr where
  n : Int
  d : Int
  deriving DecidableEq, Repr

/-- `cube`: the corners at xy, x, y, 1. -/
structure Cube where
  a : Fr
  b : Fr
  c : Fr
  e : Fr
  deriving DecidableEq, Repr

inductive Step (σ : Type) where
  | term (a : Int) (r : σ)
  | bound (p q r s : Int) (y : σ)
  | wait (r : σ)
  | last

/-- An input: not read yet, or read; then there is a rest, or it has ended (`none`). -/
inductive Input (σ : Type) where
  | whole (s : σ)
  | rest (s : Option σ)

/-- `state`; w: the first input is next. -/
structure State (σ τ : Type) where
  t : Cube
  x : Input σ
  y : Input τ
  w : Bool

def Cube.map (f : Fr → Fr) (t : Cube) : Cube := ⟨f t.a, f t.b, f t.c, f t.e⟩
def corners (t : Cube) : List Fr := [t.a, t.b, t.c, t.e]
def turned (t : Cube) : Cube := ⟨t.a, t.c, t.b, t.e⟩

def plus (a : Int) (f : Fr) (b : Int) (g : Fr) : Fr := ⟨a * f.n + b * g.n, a * f.d + b * g.d⟩

def common (t : Cube) : Nat :=
  Nat.gcd (Nat.gcd (Nat.gcd (Int.gcd t.a.n t.a.d) (Int.gcd t.b.n t.b.d)) (Int.gcd t.c.n t.c.d)) (Int.gcd t.e.n t.e.d)
def lowest (t : Cube) : Cube :=
  if 1 < common t then t.map fun f => ⟨f.n / (common t : Int), f.d / (common t : Int)⟩ else t

def upright (t : Cube) : Cube := if t.a.d + t.b.d + t.c.d + t.e.d < 0 then t.map fun f => ⟨-f.n, -f.d⟩ else t

/-- `below`, for two corners. -/
def Less (f g : Fr) : Prop := f.n * g.d < g.n * f.d
instance (f g : Fr) : Decidable (Less f g) := inferInstanceAs (Decidable (_ < _))
def Fr.Zero (f : Fr) : Prop := f.n = 0 ∧ f.d = 0
instance (f : Fr) : Decidable f.Zero := inferInstanceAs (Decidable (_ ∧ _))
/-- `all_right`, for one corner. -/
def Fr.Okay (f : Fr) : Prop := (f.d = 0 ∧ 0 < f.n) ∨ 0 < f.d
instance (f : Fr) : Decidable f.Okay := inferInstanceAs (Decidable (_ ∨ _))

def extremes : List Fr → Fr → Fr → Fr × Fr
  | [], lo, hi => (lo, hi)
  | f :: l, lo, hi => if Less f lo then extremes l f hi else if Less hi f then extremes l lo f else extremes l lo hi

def range (fs : List Fr) : Option (Fr × Fr) :=
  match fs.filter (fun f => ¬f.Zero) with
  | [] => none
  | f :: l => if ∀ g ∈ f :: l, g.Okay then some (extremes l f f) else none

def powerOver (a w k : Int) : Int := if a ≤ w * k ∨ w ≤ 0 ∨ k ≤ 0 then k else powerOver a w (2 * k)
termination_by (a - w * k).toNat
decreasing_by
  have : 0 < w * k := Int.mul_pos (by omega) (by omega)
  rw [show w * (2 * k) = 2 * (w * k) by rw [Int.mul_left_comm]]
  omega

def width (lo hi : Fr) : Int := hi.n * lo.d - lo.n * hi.d

def looser (lo hi : Fr) : Fr × Fr :=
  if 0 < hi.d ∧ 0 < width lo hi then
    let k := powerOver (8 * lo.d * hi.d) (width lo hi) 1
    (⟨lo.n * k / lo.d, k⟩, ⟨-(-(hi.n * k) / hi.d), k⟩)
  else (lo, hi)

def afterTerm (q : Int) (f : Fr) : Fr := ⟨f.d, f.n - q * f.d⟩
def afterBound (lo hi : Fr) (f : Fr) : Fr := ⟨lo.d * f.n - lo.n * f.d, hi.n * f.d - hi.d * f.n⟩

variable {σ τ : Type}

/-- `output`, for a cube that is upright. -/
def output (n : Nat) (t : Cube) (x : Option σ) (y : Option τ) (w : Bool) : Option (Step (State σ τ)) :=
  match range (corners t) with
  | none => none
  | some (lo, hi) =>
    if lo.d = 0 then some .last
    else if 0 < hi.d ∧ lo.n / lo.d = hi.n / hi.d then
      some (.term (lo.n / lo.d) ⟨t.map (afterTerm (lo.n / lo.d)), .rest x, .rest y, w⟩)
    else if n = 0 ∧ ¬(lo.n = 0 ∧ hi.d = 0) then
      let l := looser lo hi
      some (.bound l.2.n l.1.n l.2.d l.1.d ⟨lowest (t.map (afterBound l.1 l.2)), .rest x, .rest y, w⟩)
    else none

/-- `take`; or the rest, if the step says nothing. -/
def read (s : Step σ) (t : Cube) : σ ⊕ (Cube × Option σ) :=
  match s with
  | .term a r => .inr (⟨plus a t.a 1 t.c, plus a t.b 1 t.e, t.a, t.b⟩, some r)
  | .bound p q r s y => .inr (lowest ⟨plus p t.a r t.c, plus p t.b r t.e, plus q t.a s t.c, plus q t.b s t.e⟩, some y)
  | .wait r => .inl r
  | .last => .inr (⟨t.a, t.b, t.a, t.b⟩, none)

def distance (f g : Fr) : Option Fr := if 0 < f.d ∧ 0 < g.d then some ⟨((f.n * g.d - g.n * f.d).natAbs : Int), f.d * g.d⟩ else none

/-- `reads_x`, if neither input has ended. -/
def readsX (t : Cube) (w : Bool) : Bool :=
  match distance t.a t.c, distance t.b t.e, distance t.a t.b, distance t.c t.e with
  | some p, some q, some r, some s =>
    let p1 := if Less p q then q else p
    ¬Less p1 r ∧ ¬Less p1 s
  | _, _, _, _ => w

/-- `waited`, if both inputs have been read. -/
def waited (t : Cube) (x : Option σ) (y : Option τ) (w : Bool) : Step (State σ τ) :=
  match output 0 (upright t) x y w with
  | some s => s
  | none => .wait ⟨t, .rest x, .rest y, w⟩

/-- `advance`, once both inputs have been read. -/
def go (next1 : σ → Step σ) (next2 : τ → Step τ) (n : Nat) (t : Cube) (x : Option σ) (y : Option τ) (w : Bool) : Step (State σ τ) :=
  match output n (upright t) x y w with
  | some s => s
  | none =>
    match n with
    | 0 => .wait ⟨t, .rest x, .rest y, w⟩
    | n + 1 =>
      let one (x1 : σ) : Step (State σ τ) :=
        match read (next1 x1) t with
        | .inl x2 => waited t (some x2) y w
        | .inr (u, r) => go next1 next2 n u r y false
      let two (y1 : τ) : Step (State σ τ) :=
        match read (next2 y1) (turned t) with
        | .inl y2 => waited t x (some y2) w
        | .inr (u, r) => go next1 next2 n (turned u) x r true
      match x, y with
      | none, none => if t.a.n = 0 then .wait ⟨t, .rest x, .rest y, w⟩ else .last
      | some x1, none => one x1
      | none, some y1 => two y1
      | some x1, some y1 => if readsX (upright t) w then one x1 else two y1

def advanceY (next1 : σ → Step σ) (next2 : τ → Step τ) (n : Nat) (t : Cube) (x : Option σ) (y : Input τ) (w : Bool) : Step (State σ τ) :=
  match y with
  | .rest y => go next1 next2 n t x y w
  | .whole y1 =>
    match read (next2 y1) (turned t) with
    | .inl y2 => .wait ⟨t, .rest x, .whole y2, w⟩
    | .inr (u, r) => go next1 next2 n (turned u) x r w

def advance (next1 : σ → Step σ) (next2 : τ → Step τ) (n : Nat) (s : State σ τ) : Step (State σ τ) :=
  match s.x with
  | .rest x => advanceY next1 next2 n s.t x s.y s.w
  | .whole x1 =>
    match read (next1 x1) s.t with
    | .inl x2 => .wait ⟨s.t, .whole x2, s.y, s.w⟩
    | .inr (u, r) => advanceY next1 next2 n u r s.y s.w

/-- The machine of `combine`. -/
def combine (next1 : σ → Step σ) (next2 : τ → Step τ) : State σ τ → Step (State σ τ) := advance next1 next2 4
def start (t : Cube) (x : σ) (y : τ) : State σ τ := ⟨t, .whole x, .whole y, true⟩

def addCube : Cube := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
def subCube : Cube := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩
def mulCube : Cube := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
def divCube : Cube := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩

/-- `terms_then_end`. -/
def listNext : List Int → Step (List Int)
  | [] => .last
  | a :: l => .term a l
/-- `continued_fraction` of n / d. -/
def terms (n : Int) (d : Nat) : List Int := if _h : d = 0 then [] else n / d :: terms d (n % d).toNat
termination_by d
decreasing_by
  have := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos n (show (0 : Int) < d by omega)
  omega

/-- `exact_sqrt` of n / q, and `sqrt_terms`; k is n times q. -/
inductive Root where
  | first (k q : Nat)
  | terms (k : Nat) (m d a : Int)
def rootNext : Root → Step Root
  | .first k q => .bound 1 0 0 q (.terms k 0 1 (Nat.sqrt k))
  | .terms k m d a =>
    let m1 := d * a - m
    let d1 := (k - m1 * m1) / d
    .term a (.terms k m1 d1 ((Nat.sqrt k + m1) / d1))

/-- `exact_pi` and `pi_from`. -/
def piNext (k : Nat) : Step Nat := if k = 0 then .bound 0 4 1 0 1 else .bound (2 * k - 1) (k * k) 1 0 (k + 1)

def found (t : Cube) : Option (Fr × Fr) :=
  match range (corners (upright t)) with
  | some (lo, hi) => if 0 < lo.d ∧ 0 < hi.d then some (lo, hi) else none
  | none => none

/-- The answer of `narrow`, for a width of 1 / k, if there are n steps left. -/
def enough (n : Nat) (t : Cube) (x : Input σ) (k : Nat) : Option (Fr × Fr) :=
  match x with
  | .whole _ => none
  | .rest o =>
    match found t with
    | some (lo, hi) => if n = 0 ∨ o.isNone ∨ width lo hi * k ≤ hi.d * lo.d then some (lo, hi) else none
    | none => none

def narrow (next : σ → Step σ) (n : Nat) (t : Cube) (x : Input σ) (k : Nat) : Option (Fr × Fr) :=
  match enough n t x k with
  | some z => some z
  | none =>
    match n, x with
    | 0, _ => none
    | _ + 1, .rest none => none
    | n + 1, .rest (some s) =>
      match read (next s) t with
      | .inl r => narrow next n t (.rest (some r)) k
      | .inr (u, r) => narrow next n u (.rest r) k
    | n + 1, .whole s =>
      match read (next s) t with
      | .inl r => narrow next n t (.whole r) k
      | .inr (u, r) => narrow next n u (.rest r) k

def oneCube : Cube := ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩
/-- `enclose` with a width of 1 / k. -/
def enclose (next : σ → Step σ) (s : σ) (k n : Nat) : Option (Fr × Fr) := narrow next n oneCube (.whole s) k

/-- `precise_ratio` of a value. -/
def ratioBall (f : Fr) (p : Int) : Result Ball := div (lit (f.n / (Int.gcd f.n f.d : Int))) (lit (f.d / (Int.gcd f.n f.d : Int))) p

def fromExact (next : σ → Step σ) (s : σ) (p : Nat) : Result Ball :=
  match enclose next s (2 ^ p) (1000 + 100 * p) with
  | none => .error .tooFew
  | some (lo, hi) => do
    let a ← ratioBall lo p
    let b ← ratioBall hi p
    let e := Ball.common a b p
    between ((move a e).m - (move a e).r) ((move b e).m + (move b e).r) e p

/-! ### Corners -/

def Le (f g : Fr) : Prop := f.n * g.d ≤ g.n * f.d

theorem le_trans' {f g h : Fr} (of : f.Okay) (og : g.Okay) (oh : h.Okay) (a : Le f g) (b : Le g h) : Le f h := by
  unfold Le Fr.Okay at *
  have fd : 0 ≤ f.d := by omega
  have hd : 0 ≤ h.d := by omega
  rcases og with ⟨g0, gn⟩ | gd
  · rw [g0] at a b
    have : h.d = 0 := by
      apply Classical.byContradiction
      intro c
      have := Int.mul_pos gn (show 0 < h.d by omega)
      omega
    rw [this]
    have := Int.mul_nonneg (show 0 ≤ h.n by omega) fd
    omega
  · have a1 := Int.mul_le_mul_of_nonneg_right a hd
    have b1 := Int.mul_le_mul_of_nonneg_right b fd
    have e1 : f.n * g.d * h.d = f.n * h.d * g.d := by rw [Int.mul_right_comm]
    have e2 : g.n * f.d * h.d = g.n * h.d * f.d := by rw [Int.mul_right_comm]
    have e3 : h.n * g.d * f.d = h.n * f.d * g.d := by rw [Int.mul_right_comm]
    exact Int.le_of_mul_le_mul_right (by omega) gd

theorem extremes_bounds (l : List Fr) : ∀ (lo hi : Fr), lo.Okay → hi.Okay → Le lo hi → (∀ g ∈ l, g.Okay) →
    (extremes l lo hi).1.Okay ∧ (extremes l lo hi).2.Okay ∧ Le (extremes l lo hi).1 lo ∧ Le hi (extremes l lo hi).2 ∧
      Le (extremes l lo hi).1 (extremes l lo hi).2 ∧ ∀ g ∈ l, Le (extremes l lo hi).1 g ∧ Le g (extremes l lo hi).2 := by
  induction l with
  | nil => intro lo hi ol oh h _; exact ⟨ol, oh, Int.le_refl _, Int.le_refl _, h, by simp⟩
  | cons f l ih =>
    intro lo hi ol oh h all
    have of := all f (by simp)
    have al : ∀ g ∈ l, g.Okay := fun g hg => all g (by simp [hg])
    unfold extremes
    split
    · next c =>
      have c : Le f lo := by unfold Less at c; unfold Le; omega
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih f hi of oh (le_trans' of ol oh c h) al
      refine ⟨a1, a2, le_trans' a1 of ol a3 c, a4, a5, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨a3, le_trans' of oh a2 (le_trans' of ol oh c h) a4⟩
      · exact a6 g hg
    · next c =>
      have c : Le lo f := by unfold Less at c; unfold Le; omega
      split
      · next d =>
        have d : Le hi f := by unfold Less at d; unfold Le; omega
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih lo f ol of c al
        refine ⟨a1, a2, a3, le_trans' oh of a2 d a4, a5, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨le_trans' a1 ol of a3 c, a4⟩
        · exact a6 g hg
      · next d =>
        have d : Le f hi := by unfold Less at d; unfold Le; omega
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih lo hi ol oh h al
        refine ⟨a1, a2, a3, a4, a5, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨le_trans' a1 ol of a3 c, le_trans' of oh a2 d a4⟩
        · exact a6 g hg

theorem range_bounds {fs : List Fr} {lo hi : Fr} (h : range fs = some (lo, hi)) :
    lo.Okay ∧ hi.Okay ∧ Le lo hi ∧ ∀ g ∈ fs, g.Zero ∨ (g.Okay ∧ Le lo g ∧ Le g hi) := by
  unfold range at h
  split at h
  · cases h
  next f l e =>
  split at h
  case isFalse => cases h
  next all =>
  have b := extremes_bounds l f f (all f (by simp)) (all f (by simp)) (Int.le_refl _) fun g hg => all g (by simp [hg])
  have h := Option.some.inj h
  rw [h] at b
  refine ⟨b.1, b.2.1, b.2.2.2.2.1, fun g hg => ?_⟩
  by_cases z : g.Zero
  · exact .inl z
  · have m : g ∈ f :: l := by rw [← e]; simp [List.mem_filter, hg, z]
    refine .inr ⟨all g m, ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b.2.2.1, b.2.2.2.1⟩
    · exact b.2.2.2.2.2 g m

/-! ### Values -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- A rest: it is in [0, infinity]. -/
def Good (y1 y2 : K) : Prop := 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 < y1 + y2

/-- What a step says of x1 / x2, if the rest is judged by R. -/
def Matches (R : K → K → σ → Prop) (x1 x2 : K) : Step σ → Prop
  | .term a r => ∃ y1 y2 c : K, Good y1 y2 ∧ R y1 y2 r ∧ c ≠ 0 ∧ x1 = c * ((a : K) * y1 + y2) ∧ x2 = c * y1
  | .bound p q r s y => ∃ y1 y2 c : K, Good y1 y2 ∧ R y1 y2 y ∧ c ≠ 0 ∧ x1 = c * ((p : K) * y1 + (q : K) * y2) ∧ x2 = c * ((r : K) * y1 + (s : K) * y2)
  | .wait r => R x1 x2 r
  | .last => x2 = 0

/-- All steps from the state s on are right for x1 / x2. -/
def Right (next : σ → Step σ) (x1 x2 : K) (s : σ) : Prop :=
  ∃ R : K → K → σ → Prop, R x1 x2 s ∧ ∀ x1 x2 s, R x1 x2 s → Matches R x1 x2 (next s)

theorem Matches.mono {R S : K → K → σ → Prop} (h : ∀ x1 x2 s, R x1 x2 s → S x1 x2 s) {x1 x2 : K} {s : Step σ} (m : Matches R x1 x2 s) : Matches S x1 x2 s := by
  cases s with
  | term a r => obtain ⟨y1, y2, c, g, hr, e⟩ := m; exact ⟨y1, y2, c, g, h _ _ _ hr, e⟩
  | bound p q r s y => obtain ⟨y1, y2, c, g, hr, e⟩ := m; exact ⟨y1, y2, c, g, h _ _ _ hr, e⟩
  | wait r => exact h _ _ _ m
  | last => exact m

theorem Right.step {next : σ → Step σ} {x1 x2 : K} {s : σ} (h : Right next x1 x2 s) : Matches (Right next) x1 x2 (next s) := by
  obtain ⟨R, r, all⟩ := h
  exact (all _ _ _ r).mono fun _ _ _ q => ⟨R, q, all⟩

/-- The values at which a cube is read: the numerator and the denominator. -/
def num (t : Cube) (x1 x2 y1 y2 : K) : K := (t.a.n : K) * (x1 * y1) + (t.b.n : K) * (x1 * y2) + (t.c.n : K) * (x2 * y1) + (t.e.n : K) * (x2 * y2)
def den (t : Cube) (x1 x2 y1 y2 : K) : K := (t.a.d : K) * (x1 * y1) + (t.b.d : K) * (x1 * y2) + (t.c.d : K) * (x2 * y1) + (t.e.d : K) * (x2 * y2)

theorem corner_cast {f lo hi : Fr} (h : f.Zero ∨ (f.Okay ∧ Le lo f ∧ Le f hi)) {w : K} (hw : 0 ≤ w) :
    0 ≤ (f.d : K) * w ∧ (lo.n : K) * ((f.d : K) * w) ≤ (f.n : K) * w * (lo.d : K) ∧ (f.n : K) * w * (hi.d : K) ≤ (hi.n : K) * ((f.d : K) * w) := by
  rcases h with ⟨h1, h2⟩ | ⟨ok, h1, h2⟩
  · rw [h1, h2, Ring.intCast_zero]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · have d := le_cast (K := K) (show 0 ≤ f.d by unfold Fr.Okay at ok; omega)
    have a := le_cast (K := K) h1
    have b := le_cast (K := K) h2
    rw [Ring.intCast_zero] at d
    rw [Ring.intCast_mul, Ring.intCast_mul] at a b
    have a := OrderedRing.mul_le_mul_of_nonneg_right a hw
    have b := OrderedRing.mul_le_mul_of_nonneg_right b hw
    refine ⟨OrderedRing.mul_nonneg d hw, ?_, ?_⟩ <;> grind

/-- A value lies between the least and the greatest corner. -/
theorem value_between {t : Cube} {lo hi : Fr} (h : range (corners t) = some (lo, hi)) {x1 x2 y1 y2 : K} (gx : Good x1 x2) (gy : Good y1 y2) :
    0 ≤ den t x1 x2 y1 y2 ∧ (lo.n : K) * den t x1 x2 y1 y2 ≤ num t x1 x2 y1 y2 * (lo.d : K) ∧
      num t x1 x2 y1 y2 * (hi.d : K) ≤ (hi.n : K) * den t x1 x2 y1 y2 := by
  have b := (range_bounds h).2.2.2
  have a := corner_cast (b t.a (by simp [corners])) (OrderedRing.mul_nonneg gx.1 gy.1)
  have b1 := corner_cast (b t.b (by simp [corners])) (OrderedRing.mul_nonneg gx.1 gy.2.1)
  have c := corner_cast (b t.c (by simp [corners])) (OrderedRing.mul_nonneg gx.2.1 gy.1)
  have e := corner_cast (b t.e (by simp [corners])) (OrderedRing.mul_nonneg gx.2.1 gy.2.1)
  unfold num den
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- z1 / z2 is the value of t, up to a common factor. -/
def IsValue (t : Cube) (z1 z2 x1 x2 y1 y2 : K) : Prop := ∃ c : K, c ≠ 0 ∧ z1 = c * num t x1 x2 y1 y2 ∧ z2 = c * den t x1 x2 y1 y2

theorem cast_ne {k : Int} (h : k ≠ 0) : (k : K) ≠ 0 := by
  rcases (show k < 0 ∨ 0 < k by omega) with c | c
  · have := lt_cast (K := K) c; rw [Ring.intCast_zero] at this; grind
  · have := lt_cast (K := K) c; rw [Ring.intCast_zero] at this; grind

theorem mul_ne {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  apply hb
  have : b = a * b * a⁻¹ := by grind
  rw [this, h]; grind

/-- A cube with a common factor k. -/
theorem value_factor {t u : Cube} {k : Int} (k0 : k ≠ 0) (h : t = u.map fun f => ⟨k * f.n, k * f.d⟩) {z1 z2 x1 x2 y1 y2 : K} (v : IsValue t z1 z2 x1 x2 y1 y2) :
    IsValue u z1 z2 x1 x2 y1 y2 := by
  obtain ⟨c, c0, h1, h2⟩ := v
  refine ⟨c * k, mul_ne c0 (cast_ne k0), ?_, ?_⟩
  · rw [h1, h]; simp only [num, Cube.map, Ring.intCast_mul]; grind
  · rw [h2, h]; simp only [den, Cube.map, Ring.intCast_mul]; grind

theorem lowest_factor (t : Cube) : ∃ k : Int, k ≠ 0 ∧ t = (lowest t).map fun f => ⟨k * f.n, k * f.d⟩ := by
  unfold lowest
  split
  · next h =>
    refine ⟨common t, by omega, ?_⟩
    have d : ∀ m : Nat, m ∣ common t → ∀ z : Int, common t ∣ z.natAbs → ((common t : Nat) : Int) * (z / ((common t : Nat) : Int)) = z := by
      intro _ _ z hz
      exact Int.mul_ediv_cancel' (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hz))
    have d := d 1 (Nat.one_dvd _)
    have g1 : common t ∣ Nat.gcd (Nat.gcd (Int.gcd t.a.n t.a.d) (Int.gcd t.b.n t.b.d)) (Int.gcd t.c.n t.c.d) := Nat.gcd_dvd_left _ _
    have g2 := Nat.dvd_trans g1 (Nat.gcd_dvd_left _ _)
    have ga := Nat.dvd_trans g2 (Nat.gcd_dvd_left _ _)
    have gb := Nat.dvd_trans g2 (Nat.gcd_dvd_right _ _)
    have gc := Nat.dvd_trans g1 (Nat.gcd_dvd_right _ _)
    have ge : common t ∣ Int.gcd t.e.n t.e.d := Nat.gcd_dvd_right _ _
    have l : ∀ f : Fr, common t ∣ Int.gcd f.n f.d → common t ∣ f.n.natAbs ∧ common t ∣ f.d.natAbs := fun f hf =>
      ⟨Nat.dvd_trans hf (Nat.gcd_dvd_left _ _), Nat.dvd_trans hf (Nat.gcd_dvd_right _ _)⟩
    simp only [Cube.map]
    rw [d _ (l _ ga).1, d _ (l _ ga).2, d _ (l _ gb).1, d _ (l _ gb).2, d _ (l _ gc).1, d _ (l _ gc).2, d _ (l _ ge).1, d _ (l _ ge).2]
  · refine ⟨1, by omega, ?_⟩
    simp only [Cube.map, Int.one_mul]

theorem value_lowest {t : Cube} {z1 z2 x1 x2 y1 y2 : K} (v : IsValue t z1 z2 x1 x2 y1 y2) : IsValue (lowest t) z1 z2 x1 x2 y1 y2 := by
  obtain ⟨k, k0, h⟩ := lowest_factor t
  exact value_factor k0 h v

theorem value_upright {t : Cube} {z1 z2 x1 x2 y1 y2 : K} (v : IsValue t z1 z2 x1 x2 y1 y2) : IsValue (upright t) z1 z2 x1 x2 y1 y2 := by
  unfold upright
  split
  · refine value_factor (k := -1) (by omega) ?_ v
    simp only [Cube.map, Int.neg_mul_neg, Int.one_mul]
  · exact v

/-! ### Steps -/

/-- An input that has ended has no influence on the value any more. -/
def Shape (t : Cube) (x : Option σ) (y : Option τ) : Prop := (x = none → t.c = t.a ∧ t.e = t.b) ∧ (y = none → t.b = t.a ∧ t.e = t.c)

theorem Shape.map {t : Cube} {x : Option σ} {y : Option τ} (h : Shape t x y) (f : Fr → Fr) : Shape (t.map f) x y := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h.1 e; simp only [Cube.map]; rw [this.1, this.2]; exact ⟨rfl, rfl⟩
  · have := h.2 e; simp only [Cube.map]; rw [this.1, this.2]; exact ⟨rfl, rfl⟩
theorem Shape.lowest {t : Cube} {x : Option σ} {y : Option τ} (h : Shape t x y) : Shape (lowest t) x y := by
  unfold Gosper.lowest; split
  · exact h.map _
  · exact h
theorem Shape.upright {t : Cube} {x : Option σ} {y : Option τ} (h : Shape t x y) : Shape (upright t) x y := by
  unfold Gosper.upright; split
  · exact h.map _
  · exact h

variable {next1 : σ → Step σ} {next2 : τ → Step τ}

/-- An input that has been read. -/
def Rest (next : σ → Step σ) (x1 x2 : K) (x : Option σ) : Prop := Good x1 x2 ∧ ∀ s, x = some s → Right next x1 x2 s
def InputIs (next : σ → Step σ) (x1 x2 : K) : Input σ → Prop
  | .whole s => (x1 ≠ 0 ∨ x2 ≠ 0) ∧ Right next x1 x2 s
  | .rest x => Rest next x1 x2 x
def ShapeOf (t : Cube) (x : Input σ) (y : Input τ) : Prop :=
  (x = .rest none → t.c = t.a ∧ t.e = t.b) ∧ (y = .rest none → t.b = t.a ∧ t.e = t.c)

/-- A state of `combine` stands for z1 / z2. -/
def StateIs (next1 : σ → Step σ) (next2 : τ → Step τ) (z1 z2 : K) (s : State σ τ) : Prop :=
  (z1 ≠ 0 ∨ z2 ≠ 0) ∧ ∃ x1 x2 y1 y2 : K, InputIs next1 x1 x2 s.x ∧ InputIs next2 y1 y2 s.y ∧ ShapeOf s.t s.x s.y ∧ IsValue s.t z1 z2 x1 x2 y1 y2

theorem shape_rest {t : Cube} {x : Option σ} {y : Option τ} (h : Shape t x y) : ShapeOf t (.rest x) (.rest y) :=
  ⟨fun e => h.1 (by cases e; rfl), fun e => h.2 (by cases e; rfl)⟩

theorem powerOver_pos (a w k : Int) (hk : 0 < k) : 0 < powerOver a w k := by
  unfold powerOver
  split
  · exact hk
  · next h => exact powerOver_pos a w (2 * k) (by omega)
termination_by (a - w * k).toNat
decreasing_by
  have : 0 < w * k := Int.mul_pos (by omega) (by omega)
  rw [show w * (2 * k) = 2 * (w * k) by rw [Int.mul_left_comm]]
  omega

/-- An outer bound is found, and is not empty. -/
theorem looser_bounds {lo hi : Fr} (ol : 0 < lo.d) (oh : hi.Okay) (h : ¬(0 < hi.d ∧ lo.n / lo.d = hi.n / hi.d)) (le : Le lo hi) :
    let l := looser lo hi
    0 < l.1.d ∧ 0 ≤ l.2.d ∧ Le l.1 lo ∧ Le hi l.2 ∧ 0 < width l.1 l.2 ∧ l.2.Okay := by
  have w0 : 0 < width lo hi := by
    unfold width; unfold Le at le
    rcases oh with ⟨h0, h1⟩ | h1
    · rw [h0]; have := Int.mul_pos h1 ol; omega
    · rcases (show lo.n * hi.d < hi.n * lo.d ∨ lo.n * hi.d = hi.n * lo.d by omega) with c | c
      · omega
      · exfalso; apply h; refine ⟨h1, ?_⟩
        rw [← Int.mul_ediv_mul_of_pos_left lo.n lo.d h1, ← Int.mul_ediv_mul_of_pos_left hi.n hi.d ol, c, Int.mul_comm lo.d hi.d]
  unfold looser
  split
  · next c =>
    have k0 : 0 < powerOver (8 * lo.d * hi.d) (width lo hi) 1 := by
      exact powerOver_pos _ _ _ (by omega)
    dsimp only
    generalize powerOver (8 * lo.d * hi.d) (width lo hi) 1 = k at *
    have a := Int.ediv_mul_le (lo.n * k) (show lo.d ≠ 0 by omega)
    have b := Int.ediv_mul_le (-(hi.n * k)) (show hi.d ≠ 0 by omega)
    have l1 : Le ⟨lo.n * k / lo.d, k⟩ lo := a
    have l2 : Le hi ⟨-(-(hi.n * k) / hi.d), k⟩ := by
      show hi.n * k ≤ -(-(hi.n * k) / hi.d) * hi.d
      rw [Int.neg_mul]; omega
    refine ⟨k0, by omega, l1, l2, ?_, .inr k0⟩
    -- lo1 <= lo < hi <= hi1
    apply Classical.byContradiction
    intro n
    have ba : Le ⟨-(-(hi.n * k) / hi.d), k⟩ ⟨lo.n * k / lo.d, k⟩ := by unfold width at n; unfold Le; dsimp only at *; omega
    have t := le_trans' oh (.inr k0) (.inr ol) l2 (le_trans' (.inr k0) (.inr k0) (.inr ol) ba l1)
    unfold Le at t; unfold width at w0; omega
  · exact ⟨ol, by unfold Fr.Okay at oh; dsimp only; omega, Int.le_refl _, Int.le_refl _, w0, oh⟩

/-- lo <= z, for a smaller lo. -/
theorem lower {f g : Fr} (of : 0 < f.d) (og : 0 < g.d) (h : Le f g) {z1 z2 : K} (z0 : 0 ≤ z2) (b : (g.n : K) * z2 ≤ z1 * (g.d : K)) :
    (f.n : K) * z2 ≤ z1 * (f.d : K) := by
  have p := lt_cast (K := K) og
  have q := lt_cast (K := K) of
  have h := le_cast (K := K) h
  rw [Ring.intCast_zero] at p q
  rw [Ring.intCast_mul, Ring.intCast_mul] at h
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right h z0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right b (Std.le_of_lt q)
  exact le_of_mul p (by grind)

theorem upper {f g : Fr} (of : f.Okay) (og : 0 ≤ g.d) (h : Le f g) {z1 z2 : K} (z0 : 0 ≤ z2) (gn : f.d = 0 → 0 < g.n ∧ g.d = 0)
    (b : z1 * (f.d : K) ≤ (f.n : K) * z2) : z1 * (g.d : K) ≤ (g.n : K) * z2 := by
  rcases of with ⟨f0, _⟩ | f0
  · obtain ⟨g1, g2⟩ := gn f0
    have p := lt_cast (K := K) g1
    rw [Ring.intCast_zero] at p
    rw [g2, Ring.intCast_zero]
    have := OrderedRing.mul_nonneg (Std.le_of_lt p) z0
    grind
  · have p := lt_cast (K := K) f0
    have q := le_cast (K := K) og
    have h := le_cast (K := K) h
    rw [Ring.intCast_zero] at p q
    rw [Ring.intCast_mul, Ring.intCast_mul] at h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h z0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right b q
    exact le_of_mul p (by grind)

/-- **A step that is put out is right.** -/
theorem output_right {n : Nat} {t : Cube} {x : Option σ} {y : Option τ} {w : Bool} {s : Step (State σ τ)} (h : output n t x y w = some s)
    {z1 z2 x1 x2 y1 y2 : K} (z0 : z1 ≠ 0 ∨ z2 ≠ 0) (hx : Rest next1 x1 x2 x) (hy : Rest next2 y1 y2 y) (sh : Shape t x y)
    (v : IsValue t z1 z2 x1 x2 y1 y2) : Matches (StateIs next1 next2) z1 z2 s := by
  unfold output at h
  split at h
  · cases h
  next lo hi hr =>
  obtain ⟨d0, bl, bh⟩ := value_between hr hx.1 hy.1
  obtain ⟨ol, oh, le, _⟩ := range_bounds hr
  obtain ⟨c, c0, e1, e2⟩ := v
  -- the value itself, without the factor c
  have z0 : num t x1 x2 y1 y2 ≠ 0 ∨ den t x1 x2 y1 y2 ≠ 0 := by
    rcases z0 with h | h
    · left; intro k; apply h; rw [e1, k]; grind
    · right; intro k; apply h; rw [e2, k]; grind
  have en : ∀ f : Fr → Fr, ∀ a b : Int, (∀ g, (f g).n = a * g.n + b * g.d) →
      num (t.map f) x1 x2 y1 y2 = (a : K) * num t x1 x2 y1 y2 + (b : K) * den t x1 x2 y1 y2 := by
    intro f a b hf; simp only [num, den, Cube.map, hf, Ring.intCast_add, Ring.intCast_mul]; grind
  have ed : ∀ f : Fr → Fr, ∀ a b : Int, (∀ g, (f g).d = a * g.n + b * g.d) →
      den (t.map f) x1 x2 y1 y2 = (a : K) * num t x1 x2 y1 y2 + (b : K) * den t x1 x2 y1 y2 := by
    intro f a b hf; simp only [num, den, Cube.map, hf, Ring.intCast_add, Ring.intCast_mul]; grind
  split at h
  · next l0 =>
    cases h
    show z2 = 0
    have ln := lt_cast (K := K) (show 0 < lo.n by unfold Fr.Okay at ol; omega)
    rw [Ring.intCast_zero] at ln
    rw [l0, Ring.intCast_zero] at bl
    have : den t x1 x2 y1 y2 = 0 := by
      apply Classical.byContradiction
      intro k
      have := mul_pos ln (show 0 < den t x1 x2 y1 y2 by grind)
      grind
    rw [e2, this]; grind
  next l0 =>
  have ld : 0 < lo.d := by unfold Fr.Okay at ol; omega
  have ldK := lt_cast (K := K) ld
  rw [Ring.intCast_zero] at ldK
  split at h
  · next q =>
    cases h
    obtain ⟨hd, q⟩ := q
    have a := en (afterTerm (lo.n / lo.d)) 0 1 (fun g => by simp [afterTerm])
    have b := ed (afterTerm (lo.n / lo.d)) 1 (-(lo.n / lo.d)) (fun g => by simp only [afterTerm]; rw [Int.neg_mul]; omega)
    have hdK := lt_cast (K := K) hd
    rw [Ring.intCast_zero] at hdK
    have l1 := le_cast (K := K) (Int.ediv_mul_le lo.n l0)
    have h1 := lt_cast (K := K) (Int.lt_ediv_add_one_mul_self hi.n hd)
    rw [← q] at h1
    generalize lo.n / lo.d = Q at *
    rw [Ring.intCast_mul] at l1 h1
    rw [Ring.intCast_add, intCast_one] at h1
    rw [Ring.intCast_zero, intCast_one] at a
    rw [Ring.intCast_neg, intCast_one] at b
    -- Q <= z <= Q + 1
    have b1 : (Q : K) * den t x1 x2 y1 y2 ≤ num t x1 x2 y1 y2 := by
      have := OrderedRing.mul_le_mul_of_nonneg_right l1 d0
      exact le_of_mul ldK (by grind)
    have pd : 0 < den t x1 x2 y1 y2 := by
      apply Classical.byContradiction
      intro k
      have z : den t x1 x2 y1 y2 = 0 := by grind
      rw [z] at bh bl
      have u1 : num t x1 x2 y1 y2 ≤ 0 := le_of_mul hdK (by grind)
      have u2 : 0 ≤ num t x1 x2 y1 y2 := le_of_mul ldK (by grind)
      grind
    refine ⟨den t x1 x2 y1 y2, num t x1 x2 y1 y2 - Q * den t x1 x2 y1 y2, c, ⟨by grind, by grind, by grind⟩, ⟨by left; grind, x1, x2, y1, y2, hx, hy, shape_rest (sh.map _),
      1, by grind, ?_, ?_⟩, c0, ?_, ?_⟩
    · rw [a]; grind
    · rw [b]; grind
    · rw [e1]; grind
    · rw [e2]
  next q =>
  split at h
  case isFalse => cases h
  cases h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := looser_bounds ld oh q le
  have hinf : hi.d = 0 → 0 < (looser lo hi).2.n ∧ (looser lo hi).2.d = 0 := by
    intro h0
    have : looser lo hi = (lo, hi) := by unfold looser; rw [ite_eq_right (by omega)]
    rw [this]
    exact ⟨by unfold Fr.Okay at oh; dsimp only; omega, h0⟩
  generalize looser lo hi = l at *
  obtain ⟨l, u⟩ := l
  dsimp only at *
  have bl := lower p1 ld p3 d0 bl
  have bh := upper oh p2 p4 d0 hinf bh
  have a := en (afterBound l u) l.d (-l.n) (fun g => by simp only [afterBound]; rw [Int.neg_mul]; omega)
  have b := ed (afterBound l u) (-u.d) u.n (fun g => by simp only [afterBound]; rw [Int.neg_mul]; omega)
  rw [Ring.intCast_neg] at a b
  have W := lt_cast (K := K) p5
  unfold width at W
  rw [Ring.intCast_zero, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul] at W
  generalize num t x1 x2 y1 y2 = N at *
  generalize den t x1 x2 y1 y2 = D at *
  have r1 : (u.n : K) * ((l.d : K) * N - (l.n : K) * D) + (l.n : K) * ((u.n : K) * D - (u.d : K) * N) = ((u.n : K) * (l.d : K) - (l.n : K) * (u.d : K)) * N := by grind
  have r2 : (u.d : K) * ((l.d : K) * N - (l.n : K) * D) + (l.d : K) * ((u.n : K) * D - (u.d : K) * N) = ((u.n : K) * (l.d : K) - (l.n : K) * (u.d : K)) * D := by grind
  generalize hW : (u.n : K) * (l.d : K) - (l.n : K) * (u.d : K) = V at *
  generalize hA : (l.d : K) * N - (l.n : K) * D = A at *
  generalize hB : (u.n : K) * D - (u.d : K) * N = B at *
  have A0 : 0 ≤ A := by grind
  have B0 : 0 ≤ B := by grind
  have V0 : V ≠ 0 := by grind
  have AB : 0 < A + B := by
    apply Classical.byContradiction
    intro k
    have a0 : A = 0 := by grind
    have b0 : B = 0 := by grind
    rw [a0, b0] at r1 r2
    rcases z0 with h | h
    · exact mul_ne V0 h (by grind)
    · exact mul_ne V0 h (by grind)
  refine ⟨A, B, c * V⁻¹, ⟨A0, B0, AB⟩, ⟨?_, x1, x2, y1, y2, hx, hy, shape_rest (sh.map _).lowest, ?_⟩, mul_ne c0 ?_, ?_, ?_⟩
  · rcases (show A ≠ 0 ∨ B ≠ 0 by
      apply Classical.byContradiction; intro k
      have : A = 0 := by grind
      have : B = 0 := by grind
      grind) with h | h
    · exact .inl h
    · exact .inr h
  · refine value_lowest ⟨1, by grind, ?_, ?_⟩
    · rw [a]; grind
    · rw [b]; grind
  · intro h
    have : V * V⁻¹ = 1 := by grind
    rw [h] at this; grind
  · rw [r1, e1]; grind
  · rw [r2, e2]; grind

/-- What is known after a step of x has been read. -/
theorem read_right {s : Step σ} {t u : Cube} {r : Option σ} {next : σ → Step σ} {x1 x2 : K} (x0 : x1 ≠ 0 ∨ x2 ≠ 0) (m : Matches (Right next) x1 x2 s)
    (h : read s t = .inr (u, r)) :
    ∃ v1 v2 : K, Rest next v1 v2 r ∧ (∀ z1 z2 y1 y2 : K, IsValue t z1 z2 x1 x2 y1 y2 → IsValue u z1 z2 v1 v2 y1 y2) ∧
      (r = none → u.c = u.a ∧ u.e = u.b) ∧ (t.b = t.a ∧ t.e = t.c → u.b = u.a ∧ u.e = u.c) := by
  cases s with
  | term a r =>
    simp only [read, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, c, g, hr, c0, e1, e2⟩ := m
    refine ⟨v1, v2, ⟨g, fun s hs => by cases hs; exact hr⟩, ?_, by simp, ?_⟩
    · rintro z1 z2 y1 y2 ⟨d, d0, h1, h2⟩
      refine ⟨d * c, mul_ne d0 c0, ?_, ?_⟩
      · rw [h1, e1, e2]; simp only [num, plus, Ring.intCast_add, Ring.intCast_mul, intCast_one]; grind
      · rw [h2, e1, e2]; simp only [den, plus, Ring.intCast_add, Ring.intCast_mul, intCast_one]; grind
    · rintro ⟨h1, h2⟩; simp only [h1, h2, and_self]
  | bound p q r s y =>
    simp only [read, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, c, g, hr, c0, e1, e2⟩ := m
    refine ⟨v1, v2, ⟨g, fun s hs => by cases hs; exact hr⟩, ?_, by simp, ?_⟩
    · rintro z1 z2 y1 y2 ⟨d, d0, h1, h2⟩
      refine value_lowest ⟨d * c, mul_ne d0 c0, ?_, ?_⟩
      · rw [h1, e1, e2]; simp only [num, plus, Ring.intCast_add, Ring.intCast_mul]; grind
      · rw [h2, e1, e2]; simp only [den, plus, Ring.intCast_add, Ring.intCast_mul]; grind
    · rintro ⟨h1, h2⟩
      exact (Shape.lowest (x := (none : Option σ).or (some y)) (y := (none : Option σ)) ⟨by simp, fun _ => by simp only [h1, h2, and_self]⟩).2 rfl
  | wait r => simp [read] at h
  | last =>
    simp only [read, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have x2 : x2 = 0 := m
    have x1 : x1 ≠ 0 := by grind
    refine ⟨1, 0, ⟨⟨by grind, by grind, by grind⟩, by simp⟩, ?_, by simp, ?_⟩
    · rintro z1 z2 y1 y2 ⟨d, d0, h1, h2⟩
      refine ⟨d * _, mul_ne d0 x1, ?_, ?_⟩
      · rw [h1, x2]; simp only [num]; grind
      · rw [h2, x2]; simp only [den]; grind
    · rintro ⟨h1, _⟩; exact ⟨h1, h1⟩

theorem read_wait {s : Step σ} {t : Cube} {r : σ} {next : σ → Step σ} {x1 x2 : K} (m : Matches (Right next) x1 x2 s) (h : read s t = .inl r) :
    Right next x1 x2 r := by
  cases s with
  | wait r => simp only [read, Sum.inl.injEq] at h; subst h; exact m
  | _ => simp [read] at h

theorem value_turned {t : Cube} {z1 z2 x1 x2 y1 y2 : K} (v : IsValue t z1 z2 x1 x2 y1 y2) : IsValue (turned t) z1 z2 y1 y2 x1 x2 := by
  obtain ⟨c, c0, h1, h2⟩ := v
  refine ⟨c, c0, ?_, ?_⟩
  · rw [h1]; simp only [num, turned]; grind
  · rw [h2]; simp only [den, turned]; grind

theorem Good.ne {x1 x2 : K} (g : Good x1 x2) : x1 ≠ 0 ∨ x2 ≠ 0 := by
  rcases (show 0 < x1 ∨ 0 < x2 by have := g.1; have := g.2.1; have := g.2.2; grind) with h | h
  · left; grind
  · right; grind

theorem state_rest {t : Cube} {x : Option σ} {y : Option τ} {w : Bool} {z1 z2 x1 x2 y1 y2 : K} (z0 : z1 ≠ 0 ∨ z2 ≠ 0) (hx : Rest next1 x1 x2 x)
    (hy : Rest next2 y1 y2 y) (sh : Shape t x y) (v : IsValue t z1 z2 x1 x2 y1 y2) : StateIs next1 next2 z1 z2 ⟨t, .rest x, .rest y, w⟩ :=
  ⟨z0, x1, x2, y1, y2, hx, hy, shape_rest sh, v⟩

theorem waited_right {t : Cube} {x : Option σ} {y : Option τ} {w : Bool} {z1 z2 x1 x2 y1 y2 : K} (z0 : z1 ≠ 0 ∨ z2 ≠ 0) (hx : Rest next1 x1 x2 x)
    (hy : Rest next2 y1 y2 y) (sh : Shape t x y) (v : IsValue t z1 z2 x1 x2 y1 y2) : Matches (StateIs next1 next2) z1 z2 (waited t x y w) := by
  unfold waited
  split
  · next h => exact output_right h z0 hx hy sh.upright (value_upright v)
  · exact state_rest z0 hx hy sh v

/-- If both inputs have ended and nothing can be put out, the one value left is over 0. -/
theorem ended_zero {n : Nat} {t : Cube} {w : Bool} (sh : Shape t (none : Option σ) (none : Option τ)) (h : output n (upright t) (none : Option σ) (none : Option τ) w = none) :
    t.a.d = 0 := by
  apply Classical.byContradiction
  intro d0
  have s := sh.upright
  have e1 := (s.1 rfl).1
  have e2 := (s.2 rfl).1
  have e3 := (s.1 rfl).2
  have pos : 0 < (upright t).a.d := by
    have e1 := (sh.1 rfl).1
    have e2 := (sh.2 rfl).1
    have e3 := (sh.1 rfl).2
    unfold upright
    rw [e3, e1, e2]
    split
    · simp only [Cube.map]; omega
    · omega
  have r : range (corners (upright t)) = some ((upright t).a, (upright t).a) := by
    unfold corners
    rw [e3, e1, e2]
    generalize (upright t).a = f at *
    have nz : ¬f.Zero := by unfold Fr.Zero; omega
    have ok : f.Okay := .inr pos
    have nl : ¬Less f f := by unfold Less; omega
    simp [range, nz, ok, extremes, nl]
  unfold output at h
  rw [r] at h
  simp only at h
  rw [ite_eq_right (by omega), ite_eq_left ⟨pos, trivial⟩] at h
  cases h

theorem go_right (n : Nat) : ∀ {t : Cube} {x : Option σ} {y : Option τ} {w : Bool} {z1 z2 x1 x2 y1 y2 : K}, (z1 ≠ 0 ∨ z2 ≠ 0) → Rest next1 x1 x2 x →
    Rest next2 y1 y2 y → Shape t x y → IsValue t z1 z2 x1 x2 y1 y2 → Matches (StateIs next1 next2) z1 z2 (go next1 next2 n t x y w) := by
  induction n with
  | zero =>
    intro t x y w z1 z2 x1 x2 y1 y2 z0 hx hy sh v
    unfold go
    split
    · next h => exact output_right h z0 hx hy sh.upright (value_upright v)
    · exact state_rest z0 hx hy sh v
  | succ n ih =>
    intro t x y w z1 z2 x1 x2 y1 y2 z0 hx hy sh v
    have one : ∀ s, x = some s → Matches (StateIs next1 next2) z1 z2 (match read (next1 s) t with
        | .inl x2 => waited t (some x2) y w
        | .inr (u, r) => go next1 next2 n u r y false) := by
      intro s hs
      have m := (hx.2 s hs).step
      split
      · next r h =>
        refine waited_right z0 ⟨hx.1, fun s' h' => by cases h'; exact read_wait m h⟩ hy ⟨by simp, sh.2⟩ v
      · next u r h =>
        obtain ⟨v1, v2, hr, hv, s1, s2⟩ := read_right hx.1.ne m h
        exact ih z0 hr hy ⟨s1, fun e => s2 (sh.2 e)⟩ (hv _ _ _ _ v)
    have two : ∀ s, y = some s → Matches (StateIs next1 next2) z1 z2 (match read (next2 s) (turned t) with
        | .inl y2 => waited t x (some y2) w
        | .inr (u, r) => go next1 next2 n (turned u) x r true) := by
      intro s hs
      have m := (hy.2 s hs).step
      split
      · next r h =>
        refine waited_right z0 hx ⟨hy.1, fun s' h' => by cases h'; exact read_wait m h⟩ ⟨sh.1, by simp⟩ v
      · next u r h =>
        obtain ⟨v1, v2, hr, hv, s1, s2⟩ := read_right hy.1.ne m h
        exact ih z0 hx hr ⟨fun e => s2 (sh.1 e), s1⟩ (value_turned (hv _ _ _ _ (value_turned v)))
    unfold go
    split
    · next h => exact output_right h z0 hx hy sh.upright (value_upright v)
    next h =>
    dsimp only
    split
    · split
      · exact state_rest z0 hx hy sh v
      · show z2 = 0
        have d := ended_zero sh h
        have e1 := (sh.1 rfl).1
        have e2 := (sh.2 rfl).1
        have e3 := (sh.1 rfl).2
        obtain ⟨c, _, _, h2⟩ := v
        rw [h2]; simp only [den, e3, e1, e2, d, Ring.intCast_zero]; grind
    · exact one _ rfl
    · exact two _ rfl
    · split
      · exact one _ rfl
      · exact two _ rfl

theorem advanceY_right {n : Nat} {t : Cube} {x : Option σ} {y : Input τ} {w : Bool} {z1 z2 x1 x2 y1 y2 : K} (z0 : z1 ≠ 0 ∨ z2 ≠ 0) (hx : Rest next1 x1 x2 x)
    (hy : InputIs next2 y1 y2 y) (sh : ShapeOf t (.rest x) y) (v : IsValue t z1 z2 x1 x2 y1 y2) :
    Matches (StateIs next1 next2) z1 z2 (advanceY next1 next2 n t x y w) := by
  unfold advanceY
  split
  · next y => exact go_right n z0 hx hy ⟨fun e => sh.1 (by rw [e]), fun e => sh.2 (by rw [e])⟩ v
  · next s =>
    have m := hy.2.step
    split
    · next r h => exact ⟨z0, x1, x2, y1, y2, hx, ⟨hy.1, read_wait m h⟩, ⟨sh.1, by simp⟩, v⟩
    · next u r h =>
      obtain ⟨v1, v2, hr, hv, s1, s2⟩ := read_right hy.1 m h
      exact go_right n z0 hx hr ⟨fun e => s2 (sh.1 (by rw [e])), s1⟩ (value_turned (hv _ _ _ _ (value_turned v)))

theorem advance_right {n : Nat} {s : State σ τ} {z1 z2 : K} (h : StateIs next1 next2 z1 z2 s) : Matches (StateIs next1 next2) z1 z2 (advance next1 next2 n s) := by
  obtain ⟨z0, x1, x2, y1, y2, hx, hy, sh, v⟩ := h
  obtain ⟨t, x, y, w⟩ := s
  dsimp only at *
  unfold advance
  dsimp only
  split
  · exact advanceY_right z0 hx hy sh v
  · next s =>
    have m := hx.2.step
    split
    · next r h => exact ⟨z0, x1, x2, y1, y2, ⟨hx.1, read_wait m h⟩, hy, ⟨by simp, sh.2⟩, v⟩
    · next u r h =>
      obtain ⟨v1, v2, hr, hv, s1, s2⟩ := read_right hx.1 m h
      exact advanceY_right z0 hr hy ⟨fun e => s1 (by cases e; rfl), fun e => s2 (sh.2 e)⟩ (hv _ _ _ _ v)

/-- **The machine of `combine` is right**, if those of its inputs are, and the value is not 0/0. -/
theorem combine_right {t : Cube} {x : σ} {y : τ} {z1 z2 x1 x2 y1 y2 : K} (z0 : z1 ≠ 0 ∨ z2 ≠ 0) (hx0 : x1 ≠ 0 ∨ x2 ≠ 0) (hy0 : y1 ≠ 0 ∨ y2 ≠ 0)
    (hx : Right next1 x1 x2 x) (hy : Right next2 y1 y2 y) (v : IsValue t z1 z2 x1 x2 y1 y2) : Right (combine next1 next2) z1 z2 (start t x y) :=
  ⟨StateIs next1 next2, ⟨z0, x1, x2, y1, y2, ⟨hx0, hx⟩, ⟨hy0, hy⟩, ⟨by simp [start], by simp [start]⟩, v⟩, fun _ _ _ h => advance_right h⟩

/-! ### Sum, difference, product, quotient -/

theorem one_ne : (1 : K) ≠ 0 := by grind
theorem small_casts : (((0 : Int) : K) = 0) ∧ (((1 : Int) : K) = 1) ∧ (((-1 : Int) : K) = -1) :=
  ⟨Ring.intCast_zero, intCast_one, by rw [Ring.intCast_neg, intCast_one]⟩

theorem add_right {x : σ} {y : τ} {a b : K} (hx : Right next1 a 1 x) (hy : Right next2 b 1 y) : Right (combine next1 next2) (a + b) 1 (start addCube x y) := by
  refine combine_right (.inr one_ne) (.inr one_ne) (.inr one_ne) hx hy ⟨1, one_ne, ?_, ?_⟩ <;>
    simp only [num, den, addCube, small_casts] <;> grind
theorem sub_right {x : σ} {y : τ} {a b : K} (hx : Right next1 a 1 x) (hy : Right next2 b 1 y) : Right (combine next1 next2) (a - b) 1 (start subCube x y) := by
  refine combine_right (.inr one_ne) (.inr one_ne) (.inr one_ne) hx hy ⟨1, one_ne, ?_, ?_⟩ <;>
    simp only [num, den, subCube, small_casts] <;> grind
theorem mul_right {x : σ} {y : τ} {a b : K} (hx : Right next1 a 1 x) (hy : Right next2 b 1 y) : Right (combine next1 next2) (a * b) 1 (start mulCube x y) := by
  refine combine_right (.inr one_ne) (.inr one_ne) (.inr one_ne) hx hy ⟨1, one_ne, ?_, ?_⟩ <;>
    simp only [num, den, mulCube, small_casts] <;> grind
theorem div_right {x : σ} {y : τ} {a b : K} (b0 : b ≠ 0) (hx : Right next1 a 1 x) (hy : Right next2 b 1 y) :
    Right (combine next1 next2) (a / b) 1 (start divCube x y) := by
  refine combine_right (.inr one_ne) (.inr one_ne) (.inr one_ne) hx hy ⟨b⁻¹, ?_, ?_, ?_⟩
  · intro h; have : b * b⁻¹ = 1 := by grind
    rw [h] at this; grind
  · simp only [num, divCube, small_casts]; grind
  · simp only [den, divCube, small_casts]; grind

/-! ### Rationals -/

def listValue : List Int → K × K
  | [] => (1, 0)
  | a :: l => ((a : K) * (listValue l).1 + (listValue l).2, (listValue l).1)

theorem list_good : ∀ {l : List Int}, (∀ a ∈ l, 0 ≤ a) → Good (listValue (K := K) l).1 (listValue l).2
  | [], _ => by simp only [listValue]; exact ⟨by grind, by grind, by grind⟩
  | a :: l, h => by
    have g := list_good (l := l) fun b hb => h b (by simp [hb])
    have a0 := le_cast (K := K) (h a (by simp))
    rw [Ring.intCast_zero] at a0
    have := OrderedRing.mul_nonneg a0 g.1
    obtain ⟨g1, g2, g3⟩ := g
    simp only [listValue]
    exact ⟨by grind, g1, by grind⟩

theorem list_right (l : List Int) (h : ∀ a ∈ l.tail, 0 ≤ a) {c : K} (c0 : c ≠ 0) : Right listNext (c * (listValue l).1) (c * (listValue (K := K) l).2) l := by
  refine ⟨fun x1 x2 l => (∀ a ∈ l.tail, 0 ≤ a) ∧ ∃ c : K, c ≠ 0 ∧ x1 = c * (listValue l).1 ∧ x2 = c * (listValue l).2, ⟨h, c, c0, rfl, rfl⟩, ?_⟩
  rintro x1 x2 l ⟨h, c, c0, e1, e2⟩
  cases l with
  | nil => show x2 = 0; rw [e2]; simp only [listValue]; grind
  | cons a l =>
    refine ⟨(listValue l).1, (listValue l).2, c, list_good h, ⟨fun b hb => h b ?_, 1, one_ne, by grind, by grind⟩, c0, e1, e2⟩
    exact List.mem_of_mem_tail hb

theorem terms_tail (n : Int) (d : Nat) : (0 ≤ n → ∀ a ∈ terms n d, 0 ≤ a) ∧ ∀ a ∈ (terms n d).tail, 0 ≤ a := by
  unfold terms
  split
  · simp
  · next h =>
    have r := (terms_tail d (n % d).toNat).1 (by omega)
    refine ⟨fun n0 a ha => ?_, fun a ha => r a (by simpa using ha)⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Int.ediv_nonneg n0 (by omega)
    · exact r a ha
termination_by d
decreasing_by
  have := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos n (show (0 : Int) < d by omega)
  omega

theorem terms_value (n : Int) (d : Nat) (h : n ≠ 0 ∨ d ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (n : K) = c * (listValue (terms n d)).1 ∧ ((d : Int) : K) = c * (listValue (terms n d)).2 := by
  unfold terms
  split
  · next d0 =>
    refine ⟨n, cast_ne (by omega), ?_, ?_⟩
    · simp only [listValue]; grind
    · rw [d0]; simp only [listValue]; rw [show ((0 : Nat) : Int) = 0 by rfl, Ring.intCast_zero]; grind
  · next d0 =>
    obtain ⟨c, c0, e1, e2⟩ := terms_value d (n % d).toNat (.inl (by omega))
    have m := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
    have := Int.mul_ediv_add_emod n d
    rw [show (((n % d).toNat : Nat) : Int) = n % d by omega] at e2
    refine ⟨c, c0, ?_, ?_⟩
    · simp only [listValue]
      have : (n : K) = ((d : Int) : K) * ((n / d : Int) : K) + ((n % d : Int) : K) := by rw [← Ring.intCast_mul, ← Ring.intCast_add, this]
      rw [this]; grind
    · simp only [listValue]; exact e1
termination_by d
decreasing_by
  have := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos n (show (0 : Int) < d by omega)
  omega

theorem Right.scale {next : σ → Step σ} {x1 x2 : K} {s : σ} (h : Right next x1 x2 s) {c : K} (c0 : c ≠ 0) : Right next (c * x1) (c * x2) s := by
  obtain ⟨R, r, all⟩ := h
  refine ⟨fun a b s => ∃ c y1 y2 : K, c ≠ 0 ∧ R y1 y2 s ∧ a = c * y1 ∧ b = c * y2, ⟨c, x1, x2, c0, r, rfl, rfl⟩, ?_⟩
  rintro a b s ⟨c, y1, y2, c0, r, rfl, rfl⟩
  have m := all _ _ _ r
  cases h : next s with
  | term q t =>
    rw [h] at m; obtain ⟨v1, v2, d, g, hr, d0, e1, e2⟩ := m
    exact ⟨v1, v2, c * d, g, ⟨1, v1, v2, one_ne, hr, by grind, by grind⟩, mul_ne c0 d0, by rw [e1]; grind, by rw [e2]; grind⟩
  | bound p q u v t =>
    rw [h] at m; obtain ⟨v1, v2, d, g, hr, d0, e1, e2⟩ := m
    exact ⟨v1, v2, c * d, g, ⟨1, v1, v2, one_ne, hr, by grind, by grind⟩, mul_ne c0 d0, by rw [e1]; grind, by rw [e2]; grind⟩
  | wait t => rw [h] at m; exact ⟨c, y1, y2, c0, m, rfl, rfl⟩
  | last => rw [h] at m; show c * y2 = 0; rw [show y2 = 0 from m]; grind

/-- `exact_ratio`. -/
theorem ratio_right (n : Int) {d : Nat} (d0 : 0 < d) : Right listNext ((n : K) / ((d : Int) : K)) 1 (terms n d) := by
  obtain ⟨c, c0, e1, e2⟩ := terms_value (K := K) n d (.inr (by omega))
  have h := list_right (terms n d) (terms_tail n d).2 c0
  rw [← e1, ← e2] at h
  have dK := cast_ne (K := K) (show (d : Int) ≠ 0 by omega)
  have := h.scale (c := ((d : Int) : K)⁻¹) (by intro k; have : ((d : Int) : K) * ((d : Int) : K)⁻¹ = 1 := by grind
                                               rw [k] at this; grind)
  rwa [show ((d : Int) : K)⁻¹ * (n : K) = (n : K) / ((d : Int) : K) by grind, show ((d : Int) : K)⁻¹ * ((d : Int) : K) = 1 by grind] at this

/-! ### Square roots -/

/-- One step of `sqrt_terms`, in whole numbers; s is the root of k, rounded down. -/
theorem root_step {k s m d : Int} (d0 : 0 < d) (dv : d ∣ k - m * m) (m1 : m ≤ s) (ds : d ≤ s + m) (l : s * s ≤ k) (u : k < (s + 1) * (s + 1))
    (ns : ∀ a : Int, a * a ≠ k) :
    let n := d * ((s + m) / d) - m
    let e := (k - n * n) / d
    d * e = k - n * n ∧ 0 < e ∧ e ∣ k - n * n ∧ n ≤ s ∧ e ≤ s + n ∧ 1 - s ≤ n := by
  dsimp only
  have q1 := Int.mul_ediv_self_le (x := s + m) (show d ≠ 0 by omega)
  have q2 := Int.lt_mul_ediv_self_add (x := s + m) d0
  have q3 : 1 ≤ (s + m) / d := Int.le_ediv_of_mul_le d0 (by omega)
  have q4 := Int.mul_le_mul_of_nonneg_left q3 (Int.le_of_lt d0)
  have dn : d ∣ k - (d * ((s + m) / d) - m) * (d * ((s + m) / d) - m) := by
    generalize (s + m) / d = a at *
    obtain ⟨j, hj⟩ := dv
    refine ⟨j - a * (d * a - 2 * m), ?_⟩
    have : k = d * j + m * m := by omega
    rw [this]; grind
  generalize hn : d * ((s + m) / d) - m = n at *
  have de := Int.mul_ediv_cancel' dn
  generalize (k - n * n) / d = e at *
  have n1 : 1 - s ≤ n := by omega
  have ns' : n ≤ s := by omega
  have sq : n * n ≤ s * s := by
    have := Int.mul_nonneg (show 0 ≤ s - n by omega) (show 0 ≤ s + n by omega)
    have : (s - n) * (s + n) = s * s - n * n := by grind
    omega
  have pos : 0 < k - n * n := by have := ns n; omega
  refine ⟨de, ?_, ⟨d, de.symm.trans (Int.mul_comm d e)⟩, ns', ?_, n1⟩
  · rw [← de] at pos
    exact Int.pos_of_mul_pos_right pos d0
  · have a := Int.mul_le_mul_of_nonneg_right (show s + 1 - n ≤ d by omega) (show 0 ≤ s + 1 + n by omega)
    have b : (s + 1 - n) * (s + 1 + n) = (s + 1) * (s + 1) - n * n := by grind
    have c : d * e < d * (s + 1 + n) := by omega
    have := Int.lt_of_mul_lt_mul_left c (Int.le_of_lt d0)
    omega

/-- `exact_sqrt` of n / q, where k = n q is no square (else it is a rational), and y its root: the number is y / q. -/
theorem sqrt_right {k q : Nat} (q0 : 0 < q) (ns : ∀ a : Int, a * a ≠ k) {y : K} (y0 : 0 ≤ y) (hy : y * y = ((k : Int) : K)) :
    Right rootNext (y / ((q : Int) : K)) 1 (.first k q) := by
  have l : ((Nat.sqrt k : Int)) * Nat.sqrt k ≤ k := by exact_mod_cast Nat.sqrt_le k
  have u : (k : Int) < ((Nat.sqrt k : Int) + 1) * (Nat.sqrt k + 1) := by exact_mod_cast Nat.lt_succ_sqrt k
  have s0 : (0 : Int) ≤ Nat.sqrt k := by omega
  have ys : ((Nat.sqrt k : Int) : K) ≤ y := by
    apply Classical.byContradiction
    intro c
    have a := le_cast (K := K) l
    rw [Ring.intCast_mul, ← hy] at a
    have b := le_cast (K := K) s0
    rw [Ring.intCast_zero] at b
    generalize ((Nat.sqrt k : Int) : K) = S at *
    have := mul_pos (show 0 < S - y by grind) (show 0 < S + y by grind)
    grind
  have s1 : (1 : Int) ≤ Nat.sqrt k := by
    apply Classical.byContradiction
    intro c
    have z : ((Nat.sqrt k : Nat) : Int) = 0 := by omega
    rw [z] at u
    have := ns 0
    have := ns 1
    omega
  refine ⟨fun x1 x2 r => match r with
    | .first k' q' => k' = k ∧ q' = q ∧ x1 = y / ((q : Int) : K) ∧ x2 = 1
    | .terms k' m d a => k' = k ∧ 0 < d ∧ d ∣ (k : Int) - m * m ∧ m ≤ Nat.sqrt k ∧ d ≤ Nat.sqrt k + m ∧ a = (Nat.sqrt k + m) / d ∧
        ∃ c : K, c ≠ 0 ∧ x1 = c * (y + (m : K)) ∧ x2 = c * (d : K), ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro x1 x2 r h
  cases r with
  | first k' q' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have qK := cast_ne (K := K) (show (q' : Int) ≠ 0 by omega)
    refine ⟨y, 1, ((q' : Int) : K)⁻¹, ⟨y0, by grind, by grind⟩, ⟨rfl, by omega, by simp, by omega, by omega, by simp, 1, one_ne, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Ring.intCast_zero]; grind
    · rw [intCast_one]; grind
    · intro z; have : ((q' : Int) : K) * ((q' : Int) : K)⁻¹ = 1 := by grind
      rw [z] at this; grind
    · rw [intCast_one, Ring.intCast_zero]; grind
    · rw [Ring.intCast_zero]; grind
  | terms k' m d a =>
    obtain ⟨rfl, d0, dv, h1, h2, rfl, c, c0, rfl, rfl⟩ := h
    have st := root_step d0 dv h1 h2 l u ns
    dsimp only at st
    simp only [rootNext]
    have dm : ((d * ((Nat.sqrt k' + m) / d) - m : Int) : K) = (d : K) * (((Nat.sqrt k' + m) / d : Int) : K) - (m : K) := by
      rw [Ring.intCast_sub, Ring.intCast_mul]
    generalize ((Nat.sqrt k' : Int) + m) / d = a at *
    generalize d * a - m = n at *
    generalize ((k' : Int) - n * n) / d = e at *
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := st
    have eK := lt_cast (K := K) e2
    have dK := lt_cast (K := K) d0
    rw [Ring.intCast_zero] at eK dK
    have g := lt_cast (K := K) (show -(Nat.sqrt k' : Int) < n by omega)
    rw [Ring.intCast_neg] at g
    have e1 : (d : K) * (e : K) = y * y - (n : K) * (n : K) := by rw [← Ring.intCast_mul, e1, Ring.intCast_sub, Ring.intCast_mul, hy]
    have p : 0 < y + (n : K) := by grind
    refine ⟨y + (n : K), (e : K), c * (d : K) * (y + (n : K))⁻¹, ⟨by grind, by grind, by grind⟩, ⟨rfl, e2, e3, e4, e5, rfl, 1, one_ne, by grind, by grind⟩,
      mul_ne (mul_ne c0 (by grind)) ?_, ?_, ?_⟩
    · intro z; have : (y + (n : K)) * (y + (n : K))⁻¹ = 1 := by grind
      rw [z] at this; grind
    · have : (d : K) * ((a : K) * (y + (n : K)) + (e : K)) = (y + (m : K)) * (y + (n : K)) := by grind
      have : c * (d : K) * (y + (n : K))⁻¹ * ((a : K) * (y + (n : K)) + (e : K)) = c * (y + (n : K))⁻¹ * ((d : K) * ((a : K) * (y + (n : K)) + (e : K))) := by grind
      rw [this, ‹(d : K) * ((a : K) * (y + (n : K)) + (e : K)) = _›]; grind
    · grind

/-! ### `enclose` -/

theorem found_sound {t : Cube} {lo hi : Fr} (h : found t = some (lo, hi)) {x : K} {x1 x2 y1 y2 : K} (gx : Good x1 x2) (gy : Good y1 y2)
    (v : IsValue t x 1 x1 x2 y1 y2) : 0 < lo.d ∧ 0 < hi.d ∧ (lo.n : K) ≤ x * (lo.d : K) ∧ x * (hi.d : K) ≤ (hi.n : K) := by
  unfold found at h
  split at h
  case h_2 => cases h
  next lo' hi' hr =>
  split at h
  case isFalse => cases h
  next p =>
  cases h
  obtain ⟨d0, bl, bh⟩ := value_between hr gx gy
  obtain ⟨c, c0, e1, e2⟩ := value_upright v
  generalize num (upright t) x1 x2 y1 y2 = N at *
  generalize den (upright t) x1 x2 y1 y2 = D at *
  have cp : 0 < c := by
    apply Classical.byContradiction
    intro k
    have := OrderedRing.mul_nonneg (show 0 ≤ -c by grind) d0
    grind
  have bl := OrderedRing.mul_le_mul_of_nonneg_left bl (Std.le_of_lt cp)
  have bh := OrderedRing.mul_le_mul_of_nonneg_left bh (Std.le_of_lt cp)
  refine ⟨p.1, p.2, ?_, ?_⟩ <;> grind

theorem narrow_sound {next : σ → Step σ} {x : K} {k : Nat} {lo hi : Fr} (n : Nat) : ∀ {t : Cube} {i : Input σ} {x1 x2 : K}, InputIs next x1 x2 i →
    IsValue t x 1 x1 x2 1 0 → narrow next n t i k = some (lo, hi) → 0 < lo.d ∧ 0 < hi.d ∧ (lo.n : K) ≤ x * (lo.d : K) ∧ x * (hi.d : K) ≤ (hi.n : K) := by
  have g1 : Good (1 : K) 0 := ⟨by grind, by grind, by grind⟩
  have base : ∀ {m : Nat} {t : Cube} {i : Input σ} {x1 x2 : K} {z : Fr × Fr}, InputIs next x1 x2 i → IsValue t x 1 x1 x2 1 0 → enough m t i k = some z →
      some z = some (lo, hi) → 0 < lo.d ∧ 0 < hi.d ∧ (lo.n : K) ≤ x * (lo.d : K) ∧ x * (hi.d : K) ≤ (hi.n : K) := by
    intro m t i x1 x2 z hr v f e
    cases e
    unfold enough at f
    split at f
    · cases f
    split at f
    · next l u fd =>
      split at f
      · cases f; exact found_sound fd hr.1 g1 v
      · cases f
    · cases f
  induction n with
  | zero =>
    intro t i x1 x2 hi' v h
    unfold narrow at h
    split at h
    · next f => exact base hi' v f h
    · cases h
  | succ n ih =>
    intro t i x1 x2 hi' v h
    unfold narrow at h
    split at h
    · next f => exact base hi' v f h
    cases i with
    | whole s =>
      dsimp only at h
      have m := hi'.2.step
      split at h
      · next r e => exact ih (i := .whole r) ⟨hi'.1, read_wait m e⟩ v h
      · next u r e =>
        obtain ⟨v1, v2, hr, hv, _⟩ := read_right hi'.1 m e
        exact ih (i := .rest r) hr (hv _ _ _ _ v) h
    | rest o =>
      cases o with
      | none => cases h
      | some s =>
        dsimp only at h
        have m := (hi'.2 s rfl).step
        split at h
        · next r e => exact ih (i := .rest (some r)) ⟨hi'.1, fun s' h' => by cases h'; exact read_wait m e⟩ v h
        · next u r e =>
          obtain ⟨v1, v2, hr, hv, _⟩ := read_right hi'.1.ne m e
          exact ih (i := .rest r) hr (hv _ _ _ _ v) h

/-- **The interval of `enclose` holds the number.** -/
theorem enclose_sound {next : σ → Step σ} {s : σ} {x : K} (hx : Right next x 1 s) {k n : Nat} {lo hi : Fr} (h : enclose next s k n = some (lo, hi)) :
    0 < lo.d ∧ 0 < hi.d ∧ (lo.n : K) / (lo.d : K) ≤ x ∧ x ≤ (hi.n : K) / (hi.d : K) := by
  obtain ⟨l0, h0, a, b⟩ := narrow_sound (x := x) n (i := .whole s) (x1 := x) (x2 := 1) ⟨.inr one_ne, hx⟩
    ⟨1, one_ne, by simp only [num, oneCube, small_casts]; grind, by simp only [den, oneCube, small_casts]; grind⟩ h
  have p := lt_cast (K := K) l0
  have q := lt_cast (K := K) h0
  rw [Ring.intCast_zero] at p q
  refine ⟨l0, h0, ?_, ?_⟩
  · apply le_of_mul p; rw [Field.div_mul_cancel (by grind)]; exact a
  · apply le_of_mul q; rw [Field.div_mul_cancel (by grind)]; exact b

/-! ### `from_exact` -/

theorem ratioBall_sound {f : Fr} (d0 : 0 < f.d) {p : Int} {c : Ball} (h : ratioBall f p = .ok c) : Holds ((f.n : K) / (f.d : K)) c := by
  have r := (div_sound (K := K) (lit_sound _) (lit_sound _) h).2
  have g0 : 0 < Int.gcd f.n f.d := Int.gcd_pos_of_ne_zero_right _ (by omega)
  have e1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left f.n f.d)
  have e2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right f.n f.d)
  have gK := cast_ne (K := K) (show ((Int.gcd f.n f.d : Nat) : Int) ≠ 0 by omega)
  have dK := cast_ne (K := K) (show f.d ≠ 0 by omega)
  generalize f.n / ((Int.gcd f.n f.d : Nat) : Int) = a at *
  generalize f.d / ((Int.gcd f.n f.d : Nat) : Int) = b at *
  have : (f.n : K) / (f.d : K) = (a : K) / (b : K) := by
    rw [← e2, Ring.intCast_mul] at dK
    rw [← e1, ← e2, Ring.intCast_mul, Ring.intCast_mul]
    grind
  rwa [this]

theorem from_exact_sound {next : σ → Step σ} {s : σ} {x : K} (hx : Right next x 1 s) {p : Nat} {c : Ball} (h : fromExact next s p = .ok c) : Holds x c := by
  unfold fromExact at h
  split at h
  · cases h
  next lo hi he =>
  obtain ⟨l0, h0, xl, xh⟩ := enclose_sound hx he
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  have ha := ratioBall_sound (K := K) l0 ha
  have hb := ratioBall_sound (K := K) h0 hb
  dsimp only at h
  generalize Ball.common a b p = e at h
  have q := zpow_pos (K := K) e
  obtain ⟨u, hu, u1, u2⟩ := holds_iff.mp (move_holds ha e)
  obtain ⟨v, hv, v1, v2⟩ := holds_iff.mp (move_holds hb e)
  rw [move_e] at hu hv
  generalize move a e = A at *
  generalize move b e = B at *
  unfold between at h
  rw [show x = x * ((2 : K) ^ e)⁻¹ * 2 ^ e by grind]
  refine round_sound (between_holds ?_ ?_) h
  · rw [Ring.intCast_sub]
    refine Std.le_trans u1 (le_of_mul q ?_)
    rw [← hu]; grind
  · rw [Ring.intCast_add]
    refine Std.le_trans (le_of_mul q ?_) v2
    rw [← hv]; grind

end
end Edoxa.Gosper
