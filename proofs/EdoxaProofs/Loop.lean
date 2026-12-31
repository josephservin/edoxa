/-
`limit` and the loop of `approximate` (lib/precise_reals.edoxa: limit_from, approximate_from, more_bits, narrow).

Both run a computation again with other numbers, `limit` with a smaller n and `approximate` with more bits. Here a
computation is any function from the number of bits (or n) to a ball or a stop. `Compare.lean` runs this against the library.

* `limit_sound`      if every F n is within 2^-n of x, and the balls of F hold F n, the ball of `limit` holds x
* `approx_sound`     **the interval of `approximate` holds a number for which the goal holds, and is no wider than Eps**.
                     The result of the trial run and the hints are any numbers here, so they cannot spoil an answer
* `approx_ends`      the loop comes to an end: each run has more bits than the one before, up to 2^20

That G only computes, and so means the same in each run, is an assumption; the compiler checks it. If G has no solution,
`approximate` fails, of which nothing is said here.
-/
import EdoxaProofs.Ball
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- `limit_from`: with n, or with the next smaller one if F n is not known well enough. -/
def limitFrom (f : Nat → Result Ball) (p : Int) (n : Nat) : Result Ball :=
  let next := if n = 0 then .error .tooFew else limitFrom f p (n * 3 / 4)
  match f n with
  | .ok b => if b.r = 0 ∨ len b.r + b.e ≤ -n then add b { m := 0, r := 1, e := -n } p else next
  | .error .tooFew => next
  | .error s => .error s
termination_by n
decreasing_by all_goals omega

/-- `limit`, where `f p` is F with p bits. -/
def limit (f : Int → Nat → Result Ball) (p : Int) : Result Ball :=
  limitFrom (f p) p (p - 2 * len p.toNat).toNat

/-- Eps = num / den. -/
structure Eps where
  num : Nat
  den : Nat

def most : Int := 1048576

/-- The interval [lo, hi] * 2^f. -/
structure Interval where
  lo : Int
  hi : Int
  f : Int

/-- `narrow`: the ball with the unit 2^T, if its own is finer. -/
def narrow (b : Ball) (t : Int) : Interval :=
  let f := Max.max b.e t
  let k := (f - b.e).toNat
  { lo := down (b.m - b.r) k, hi := -down (-(b.m + b.r)) k, f := f }

/-- Hi - Lo =< Eps. -/
def Interval.within (i : Interval) (eps : Eps) : Prop :=
  if 0 ≤ i.f then (i.hi - i.lo) * 2 ^ i.f.toNat * eps.den ≤ eps.num
  else (i.hi - i.lo) * eps.den ≤ eps.num * 2 ^ (-i.f).toNat
instance (i : Interval) (eps : Eps) : Decidable (i.within eps) := by unfold Interval.within; infer_instance

/-- `more_bits`; `last` is the number of bits and the width of the run before, if it came to an end. -/
def moreBits (p k w : Int) (last : Option (Int × Int)) : Int :=
  let n := match last with
    | some (p0, w0) => if 4 * (w0 - w) < p - p0 then 2 * p else p + k * (p - p0) / (w0 - w) + p / 16 + 16
    | none => p + k + len k.natAbs + 8
  if p < most then Min.min n most else n

/-- The number of bits after a run that stopped, without a hint. -/
def afterTrial (p t : Int) (trial : Option Int) : Int :=
  match trial with
  | some w =>
    let k := w - t - 2
    let n := 64 + k + k / 32 + 16
    if p = 64 ∧ 64 < n ∧ n ≤ most then n else 2 * p
  | none => 2 * p

/-- The same with one: for a graph, how far two runs came before they stopped tells how many bits the rest takes, about. -/
def afterStop (p t : Int) (trial : Option Int) (hint : Int) : Int :=
  let n := afterTrial p t trial
  if n < hint ∧ hint ≤ most then hint else n

inductive Answer where
  | between (i : Interval)
  | unknown
  | stopped (s : Stop)
  | unfinished

/-- `approximate_from`. After `fuel` runs it is unfinished; `approx_ends` says that this does not happen. -/
def approxFrom (run : Int → Result Ball) (trial : Option Int) (eps : Eps) (t : Int) (hint : Int → Int) :
    Nat → Int → Option (Int × Int) → Answer
  | 0, _, _ => .unfinished
  | fuel + 1, p, last =>
    if most < p then .unknown
    else match run p with
      | .ok b =>
        let i := narrow b t
        if i.within eps then .between i
        else
          let w := len b.r + 1 + b.e
          approxFrom run trial eps t hint fuel (moreBits p (w - t - 2) w last) (some (p, w))
      | .error .tooFew => approxFrom run trial eps t hint fuel (afterStop p t trial (hint p)) none
      | .error s => .stopped s

def Eps.unit (eps : Eps) : Int := len eps.num - len eps.den - 4

/-- `approximate`: `run p` is what the goal computes with p bits, `trial` the width in the trial run, if it came to an end;
`hint p` a guess after a run with p bits that stopped (only for the numbers of creals). -/
def approx (run : Int → Result Ball) (trial : Option Int) (eps : Eps) (hint : Int → Int := fun _ => 0) : Answer :=
  approxFrom run trial eps eps.unit hint (most.toNat + 1) 64 none

/-! ### `limit` -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

theorem widened {x y : K} {b c : Ball} {n : Nat} {p : Int} (h : Holds y b)
    (l : -(2 ^ (-(n : Int)) : K) ≤ x - y) (r : x - y ≤ (2 ^ (-(n : Int)) : K))
    (e : add b { m := 0, r := 1, e := -n } p = .ok c) : Holds x c := by
  have d : Holds (x - y) { m := 0, r := 1, e := -(n : Int) } := by
    unfold Holds
    have o : ((0 + ((1 : Nat) : Int) : Int) : K) = 1 := Ring.intCast_one
    have m : ((0 - ((1 : Nat) : Int) : Int) : K) = -1 := by
      rw [show (0 - ((1 : Nat) : Int) : Int) = -1 by rfl, Ring.intCast_neg, Ring.intCast_one]
    dsimp only
    rw [o, m]
    constructor <;> grind
  have := add_sound h d e
  rwa [show y + (x - y) = x by grind] at this

theorem limitFrom_sound {x : K} {v : Nat → K} {f : Nat → Result Ball} {p : Int}
    (near : ∀ n : Nat, -(2 ^ (-(n : Int)) : K) ≤ x - v n ∧ x - v n ≤ (2 ^ (-(n : Int)) : K))
    (hf : ∀ n b, f n = .ok b → Holds (v n) b) (n : Nat) {c : Ball} (h : limitFrom f p n = .ok c) : Holds x c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold limitFrom at h
    have next : (if n = 0 then .error .tooFew else limitFrom f p (n * 3 / 4) : Result Ball) = .ok c → Holds x c := by
      intro h
      split at h
      · cases h
      · exact ih _ (by omega) h
    dsimp only at h
    split at h
    · next b hb =>
      split at h
      · exact widened (hf n b hb) (near n).1 (near n).2 h
      · exact next h
    · exact next h
    · cases h

theorem limit_sound {x : K} {v : Nat → K} {f : Int → Nat → Result Ball} {p : Int}
    (near : ∀ n : Nat, -(2 ^ (-(n : Int)) : K) ≤ x - v n ∧ x - v n ≤ (2 ^ (-(n : Int)) : K))
    (hf : ∀ n b, f p n = .ok b → Holds (v n) b) {c : Ball} (h : limit f p = .ok c) : Holds x c :=
  limitFrom_sound near hf _ h

/-! ### `approximate` -/

theorem narrow_holds {x : K} {b : Ball} (h : Holds x b) (t : Int) :
    ((narrow b t).lo : K) * 2 ^ (narrow b t).f ≤ x ∧ x ≤ ((narrow b t).hi : K) * 2 ^ (narrow b t).f := by
  unfold narrow
  dsimp only
  have ef : Max.max b.e t = b.e + ((Max.max b.e t - b.e).toNat : Int) := by omega
  generalize (Max.max b.e t - b.e).toNat = k at *
  rw [ef, Field.zpow_add two_ne, Field.zpow_natCast]
  have p := Std.le_of_lt (zpow_pos (K := K) b.e)
  have lo := le_cast (K := K) (down_le (b.m - b.r) k).1
  have hi := le_cast (K := K) (show b.m + b.r ≤ -down (-(b.m + b.r)) k * 2 ^ k by
    have := (down_le (-(b.m + b.r)) k).1
    rw [Int.neg_mul]; omega)
  rw [Ring.intCast_mul, cast_pow] at lo hi
  have lo := OrderedRing.mul_le_mul_of_nonneg_right lo p
  have hi := OrderedRing.mul_le_mul_of_nonneg_right hi p
  unfold Holds at h
  constructor <;> grind

/-- The width in the field. -/
theorem within_width {i : Interval} {eps : Eps} (h : i.within eps) :
    ((i.hi : K) * 2 ^ i.f - (i.lo : K) * 2 ^ i.f) * ((eps.den : Int) : K) ≤ ((eps.num : Int) : K) := by
  unfold Interval.within at h
  split at h
  · next f0 =>
    have h := le_cast (K := K) h
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, Ring.intCast_sub] at h
    have : (2 : K) ^ i.f = 2 ^ i.f.toNat := by
      rw [← Field.zpow_natCast]; congr 1; omega
    rw [this]; grind
  · next f0 =>
    have h := le_cast (K := K) h
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, Ring.intCast_sub] at h
    have e : (2 : K) ^ i.f * 2 ^ (-i.f).toNat = 1 := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, show i.f + ((-i.f).toNat : Int) = 0 by omega, Field.zpow_zero]
    have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt (zpow_pos i.f))
    grind

theorem approxFrom_sound {S : K → Prop} {run : Int → Result Ball} (hr : ∀ p b, run p = .ok b → ∃ x, S x ∧ Holds x b)
    {trial : Option Int} {eps : Eps} {t : Int} {hint : Int → Int} (fuel : Nat) (p : Int) (last : Option (Int × Int)) {i : Interval}
    (h : approxFrom run trial eps t hint fuel p last = .between i) :
    i.within eps ∧ ∃ x, S x ∧ (i.lo : K) * 2 ^ i.f ≤ x ∧ x ≤ (i.hi : K) * 2 ^ i.f := by
  induction fuel generalizing p last with
  | zero => cases h
  | succ fuel ih =>
    unfold approxFrom at h
    split at h
    · cases h
    split at h
    · next b hb =>
      dsimp only at h
      split at h
      · next w =>
        cases h
        obtain ⟨x, s, hx⟩ := hr p b hb
        exact ⟨w, x, s, narrow_holds hx t⟩
      · exact ih _ _ h
    · exact ih _ _ h
    · cases h

/-- S x: the goal holds for x. Whatever the trial and the hints say, an interval that is found holds such an x, and Hi - Lo <= Eps. -/
theorem approx_sound {S : K → Prop} {run : Int → Result Ball} (hr : ∀ p b, run p = .ok b → ∃ x, S x ∧ Holds x b)
    (trial : Option Int) {eps : Eps} (hint : Int → Int) {i : Interval} (h : approx run trial eps hint = .between i) :
    (∃ x, S x ∧ (i.lo : K) * 2 ^ i.f ≤ x ∧ x ≤ (i.hi : K) * 2 ^ i.f) ∧
      ((i.hi : K) * 2 ^ i.f - (i.lo : K) * 2 ^ i.f) * ((eps.den : Int) : K) ≤ ((eps.num : Int) : K) := by
  have := approxFrom_sound hr _ _ _ h
  exact ⟨this.2, within_width this.1⟩

end

/-! ### The loop ends -/

theorem lt_len (n : Nat) : n < 2 ^ (len n).toNat := by
  unfold len
  split
  · next h => subst h; decide
  · have := @Nat.lt_log2_self n
    rwa [show ((n.log2 : Int) + 1).toNat = n.log2 + 1 by omega]

theorem len_le {n : Nat} (h : 0 < n) : 2 ^ (len n - 1).toNat ≤ n ∧ 1 ≤ len n := by
  unfold len
  split
  · omega
  · constructor
    · rw [show ((n.log2 : Int) + 1 - 1).toNat = n.log2 by omega]; exact Nat.log2_self_le (by omega)
    · omega

theorem len_nonneg (n : Nat) : 0 ≤ len n := by unfold len; split <;> omega

/-- 8 units are at most Eps. -/
theorem eight_units {eps : Eps} (hn : 0 < eps.num) {i : Interval} (hf : i.f = eps.unit) (hw : i.hi - i.lo ≤ 8) :
    i.within eps := by
  have a := len_le hn
  have b := lt_len eps.den
  have b0 := len_nonneg eps.den
  unfold Interval.within
  rw [hf]
  unfold Eps.unit
  generalize len eps.num = n at *
  generalize len eps.den = d at *
  have b' : (eps.den : Int) ≤ 2 ^ d.toNat := by exact_mod_cast Nat.le_of_lt b
  have a' : (2 : Int) ^ (n - 1).toNat ≤ eps.num := by exact_mod_cast a.1
  have den0 : (0 : Int) ≤ eps.den := by omega
  split
  · next h =>
    have e : (n - 1).toNat = 3 + (n - d - 4).toNat + d.toNat := by omega
    rw [e, Int.pow_add, Int.pow_add] at a'
    have q : (0 : Int) ≤ 2 ^ (n - d - 4).toNat := Int.le_of_lt (Int.pow_pos (by decide))
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hw q) den0) ?_
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left b' (Int.mul_nonneg (by decide) q)) a'
  · next h =>
    have e : (n - 1).toNat + (-(n - d - 4)).toNat = 3 + d.toNat := by omega
    have q : (0 : Int) ≤ 2 ^ (-(n - d - 4)).toNat := Int.le_of_lt (Int.pow_pos (by decide))
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right hw den0) (Int.le_trans (Int.mul_le_mul_of_nonneg_left b' (by decide)) ?_)
    refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_right a' q)
    rw [← Int.pow_add, e, Int.pow_add]
    exact Int.le_refl _

/-- If the interval is too wide, at least one bit is missing. -/
theorem missing {eps : Eps} (hn : 0 < eps.num) {b : Ball} (h : ¬(narrow b eps.unit).within eps) :
    1 ≤ len b.r + 1 + b.e - eps.unit - 2 := by
  apply Classical.byContradiction
  intro c
  apply h
  have l0 := len_nonneg b.r
  have l1 := lt_len b.r
  rcases (by omega : b.r = 0 ∨ 0 < b.r) with z | z
  · -- a single number, or two next to each other
    by_cases q : eps.unit ≤ b.e
    · have w : (narrow b eps.unit).hi - (narrow b eps.unit).lo = 0 := by
        unfold narrow down
        dsimp only
        rw [show (Max.max b.e eps.unit - b.e).toNat = 0 by omega, z]
        simp
      unfold Interval.within
      rw [w]
      split
      · simp
      · simp only [Int.zero_mul]
        exact Int.mul_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))
    · refine eight_units hn (by unfold narrow; dsimp only; omega) ?_
      unfold narrow
      dsimp only
      have d1 := down_le (b.m - b.r) (Max.max b.e eps.unit - b.e).toNat
      have d2 := down_le (-(b.m + b.r)) (Max.max b.e eps.unit - b.e).toNat
      have pp : (0 : Int) < 2 ^ (Max.max b.e eps.unit - b.e).toNat := Int.pow_pos (by decide)
      generalize (2 : Int) ^ (Max.max b.e eps.unit - b.e).toNat = Q at *
      generalize down (b.m - b.r) _ = A at *
      generalize down (-(b.m + b.r)) _ = B at *
      apply Classical.byContradiction
      intro g
      have := Int.mul_le_mul_of_nonneg_right (show A + B ≤ -9 by omega) (Int.le_of_lt pp)
      rw [Int.add_mul] at this
      omega
  · have l2 := len_le z
    refine eight_units hn (by unfold narrow; dsimp only; omega) ?_
    unfold narrow
    dsimp only
    have rb : (b.r : Int) ≤ 2 * 2 ^ (Max.max b.e eps.unit - b.e).toNat := by
      have : b.r ≤ 2 ^ ((Max.max b.e eps.unit - b.e).toNat + 1) :=
        Nat.le_trans (Nat.le_of_lt l1) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.pow_succ, Nat.mul_comm] at this
      exact_mod_cast this
    have d1 := down_le (b.m - b.r) (Max.max b.e eps.unit - b.e).toNat
    have d2 := down_le (-(b.m + b.r)) (Max.max b.e eps.unit - b.e).toNat
    have pp : (0 : Int) < 2 ^ (Max.max b.e eps.unit - b.e).toNat := Int.pow_pos (by decide)
    generalize (2 : Int) ^ (Max.max b.e eps.unit - b.e).toNat = Q at *
    generalize down (b.m - b.r) _ = A at *
    generalize down (-(b.m + b.r)) _ = B at *
    apply Classical.byContradiction
    intro g
    have := Int.mul_le_mul_of_nonneg_right (show A + B ≤ -9 by omega) (Int.le_of_lt pp)
    rw [Int.add_mul] at this
    omega

theorem afterStop_more {p t : Int} {trial : Option Int} {hint : Int} (h : 64 ≤ p) : p < afterStop p t trial hint := by
  have : p < afterTrial p t trial := by
    unfold afterTrial
    split
    · dsimp only; split <;> omega
    · omega
  unfold afterStop
  dsimp only; split <;> omega

theorem moreBits_more {p k w : Int} {last : Option (Int × Int)} (h : 64 ≤ p) (hp : p ≤ most) (hk : 1 ≤ k)
    (hl : ∀ p0 w0, last = some (p0, w0) → p0 < p) : p < moreBits p k w last := by
  have l := len_nonneg k.natAbs
  unfold moreBits
  cases last with
  | none => dsimp only; split <;> omega
  | some q =>
    obtain ⟨p0, w0⟩ := q
    have := hl p0 w0 rfl
    dsimp only
    by_cases c : 4 * (w0 - w) < p - p0
    · rw [ite_eq_left c]; split <;> omega
    · rw [ite_eq_right c]
      have : 0 ≤ k * (p - p0) / (w0 - w) :=
        Int.ediv_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      split <;> omega

theorem approxFrom_ends {run : Int → Result Ball} {trial : Option Int} {eps : Eps} {hint : Int → Int} (hn : 0 < eps.num)
    (fuel : Nat) (p : Int) (last : Option (Int × Int)) (h : 64 ≤ p) (hf : most + 1 < p + fuel)
    (hl : ∀ p0 w0, last = some (p0, w0) → p0 < p) :
    approxFrom run trial eps eps.unit hint fuel p last ≠ .unfinished ∨ fuel = 0 := by
  induction fuel generalizing p last with
  | zero => exact .inr rfl
  | succ fuel ih =>
    left
    unfold approxFrom
    split
    · intro c; cases c
    next pm =>
    have go : ∀ q l, p < q → (∀ p0 w0, l = some (p0, w0) → p0 < q) →
        approxFrom run trial eps eps.unit hint fuel q l ≠ .unfinished := by
      intro q l pq hl
      rcases ih q l (by omega) (by omega) hl with g | g
      · exact g
      · omega
    split
    · next b _ =>
      dsimp only
      split
      · intro c; cases c
      · next nw =>
        have m := moreBits_more (w := len b.r + 1 + b.e) h (by omega) (missing hn nw) hl
        refine go _ _ m ?_
        intro p0 w0 e; cases e; exact m
    · exact go _ _ (afterStop_more h) (by intro _ _ e; cases e)
    · intro c; cases c

/-- `approximate` ends if each run of the goal does: with an interval, with `unknown`, or with an error. -/
theorem approx_ends (run : Int → Result Ball) (trial : Option Int) {eps : Eps} (hint : Int → Int) (hn : 0 < eps.num) :
    approx run trial eps hint ≠ .unfinished := by
  rcases approxFrom_ends (run := run) (trial := trial) (hint := hint) hn (most.toNat + 1) 64 none (by decide) (by decide)
    (by intro _ _ e; cases e) with h | h
  · exact h
  · omega

end Edoxa.Ball
