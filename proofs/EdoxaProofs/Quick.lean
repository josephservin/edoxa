/-
`exp` of `precise` for up to 112 bits (edoxac/runtime/quick.h). QuickExp256.lean goes on to 244 bits, and has `exp` for all.

x = k log 2 + t, t = i/32 + j/1024 + u with u < 2^-10. e^(i/32) and e^(j/1024) stand in tables, e^u is a sum of 11 terms, and all of it is computed
with whole numbers, 128 bits behind the point. Nothing is rounded to a ball before the end: there the error is 20 units.

* `table32`, `table1024`, `tableLog`, `tableInverses`   each number of the tables is right: the kernel computes it again with `expLong`, which is proved
* `high_near`      the product of two numbers, too small by less than 3 units
* `part_near`      e^t
* `middle_near`    e^x for the middle of a ball
* `quick_fits`     nothing is longer than the 128 bits it has in the runtime

`check.sh` compares the tables with those of the runtime, and `Compare.lean` the balls.
-/
import EdoxaProofs.Exp
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- e^(i/32) * 2^127 -/
def exp32 : List Nat := [
  0x80000000000000000000000000000000, 0x84102b00893f64c705e841d5d4064bd3, 0x88415abbe9a76bead8d00cf112e4d4a8,
  0x8c949b83a7066b449e8c66dd40755e14, 0x910b022db7ae67ce76b441c27035c6a1, 0x95a5ac59b963ca809bb3e062cebec9a5,
  0x9a65c0b85ac1a96a7062465be33249a2, 0x9f4c6f5508ee5d51bbdee0206028ab6b, 0xa45af1e1f40c333b3de1db4dd55f29a7,
  0xa9928c067d67bb6516cc14c91b4fdb27, 0xaef48bb022ffa9da89923298baa201e1, 0xb4824965fca1967ed7cc08291bd3a598,
  0xba3d289edf7b5311a3c5b2cd849202e2, 0xc026981a3daa2e5d65cddb8c44a5ecea, 0xc640123bd8007ee126da076c298885f7,
  0xcc8b1d6a58ee609b8c7b829a74501497, 0xd3094c70f034de4b96ff7d5b6f99fcd8, 0xd9bc3ee407caf5176670eb831541ab5f,
  0xe0a5a1892b223221955289dd211002f5, 0xe7c72ec23ac545bf66c74a26eccc4bb2, 0xef22aefc071e02e544bd8397b6d52de2,
  0xf6b9f9206e0a0fc3abd8e26ffed26645, 0xfe8ef30c17c644e961db684632cb9121]
/-- e^(j/1024) * 2^127 -/
def exp1024 : List Nat := [
  0x80000000000000000000000000000000, 0x80200400555aaaeef1c7367437493bd5, 0x80401002ab0008893ea0eadeb97a6479,
  0x8060240901b040d4e744a71efe4d3866, 0x808040155aabbbe9451521693554f733, 0x80a06429b7b3420310cc773a8a236bc9,
  0x80c090481b081ba06f2ac8f58cb02cd4, 0x80e0c472876c31a505a8f6f454bcea20, 0x810100ab00222d861931c15e39b44e99,
  0x812144f388ed997eb8e40caf5f58b8b4, 0x8141914e261300cbf6e18da0ea8ed3a5, 0x8161e5bcdc580ff1312da00178b1fca3,
  0x81824241b103b5046ca08d0e773b6516, 0x81a2a6dea9de4002c3f4070041291ccf, 0x81c31395cd31832cecee20bc7b91b34f,
  0x81e3886921c8f36bd5b08a0413400594, 0x8204055aaef1c8bd5c3259f4822735a2, 0x82248a6c7c7b1ea921eb3356ad10d664,
  0x824517a092b614bd7db70ff8c0313422, 0x8265acf8fa75ef148dfa8233fc6b810d, 0x82864a77bd1036e16d0fbdc36f1fc743,
  0x82a6f01ee45cdb058a053b351b7f162b, 0x82c79df07ab650ae27b74b8436b9b9ef, 0x82e853ee8af9b3fa044e73d0c80bb990,
  0x8309121b2086e8a72b2cebaf4adbb70d, 0x8329d8784740bac8f3561b31e3f800e1, 0x834aa7080b8cff862c5b78945ba79cff,
  0x836b7dcc7a54b5df7bdaa85c64edccbd, 0x838c5cc7a104277ded9945c8cf3484c2, 0x83ad43fb8d8b0989b84b3c941ac6253f,
  0x83ce336a4e5c9d8939112059924302f7, 0x83ef2b15f26fd24827bc71578bc8b40e]
/-- 2^128 / q!, from q = 2 on -/
def inverses : List Nat := [
  0x80000000000000000000000000000000, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0x02222222222222222222222222222222, 0x005b05b05b05b05b05b05b05b05b05b0, 0x000d00d00d00d00d00d00d00d00d00d0,
  0x0001a01a01a01a01a01a01a01a01a01a, 0x00002e3bc74aad8e671f5583911ca002, 0x0000049f93edde27d71cbbc05b4fa999,
  0x0000006b99159fd5138e3f9d1f92e0df]
/-- log 2 * 2^192 -/
def logTwo : Nat := 0xb17217f7d1cf79abc9e3b39803f2f6af40f343267298b62d

/-- a b / 2^128 from the halves of a and b, without the product of the lower ones. -/
def high (a b : Nat) : Nat :=
  let a1 := a / 2 ^ 64; let a0 := a % 2 ^ 64; let b1 := b / 2 ^ 64; let b0 := b % 2 ^ 64
  a1 * b1 + a1 * b0 / 2 ^ 64 + a0 * b1 / 2 ^ 64

/-- 1/q! + u/(q+1)! + ... + u^(11-q)/11!, for the numbers 1/q!, ..., 1/11!. -/
def horner (u : Nat) : List Nat → Nat
  | [] => 0
  | [f] => f
  | f :: fs => f + high (horner u fs) u

/-- e^t 2^126 for t = T / 2^128. -/
def expPart (T : Nat) : Nat :=
  let u := T % 2 ^ 118
  let g := u + high (high u u) (horner u inverses)
  let e := high (exp32.getD (T / 2 ^ 123) 0) (exp1024.getD (T / 2 ^ 118 % 32) 0)
  e + high e g

/-- The rest t and the exponent k of the number V / 2^128, or of its negative. -/
def reduced (V : Nat) (neg : Bool) : Option (Nat × Int) :=
  let k := V / 2 ^ 88 * 0xb8aa3b295c17f0bb / 2 ^ 103
  let H := k * logTwo / 2 ^ 64
  if H ≤ V ∧ V - H < 23 * 2 ^ 123 then
    if neg then if V - H ≤ logTwo / 2 ^ 64 then some (logTwo / 2 ^ 64 - (V - H), -(k : Int) - 1) else none
    else some (V - H, k)
  else none

/-- e^x for the middle of the ball, if it is for this. -/
def quickMiddle (x : Ball) (p : Int) : Option Ball :=
  if 4 ≤ p ∧ p ≤ 112 ∧ x.m ≠ 0 ∧ len x.m.natAbs ≤ 120 ∧ len x.r ≤ 32 ∧ -2 ^ 40 ≤ x.e ∧ x.e ≤ 2 ^ 40 ∧ len x.m.natAbs + x.e ≤ 20 then
    match reduced (shift x.m.natAbs (x.e + 128)) (x.m < 0) with
    | some (t, k) => if t < 23 * 2 ^ 123 then some { m := expPart t, r := 20, e := k - 126 } else none
    | none => none
  else none

/-! ### The tables -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Is the ball between a / 2^s and b / 2^s? -/
def inside (r : Result Ball) (a b : Nat) (s : Nat) : Bool := match r with
  | .ok c => decide (-400 ≤ c.e ∧ (a : Int) * 2 ^ (400 - s) ≤ (c.m - c.r) * 2 ^ (c.e + 400).toNat ∧
      (c.m + c.r) * 2 ^ (c.e + 400).toNat ≤ (b : Int) * 2 ^ (400 - s) ∧ s ≤ 400)
  | .error _ => false

theorem table32 : ∀ i : Nat, i < 23 →
    inside (expLong { m := (i : Int), r := 0, e := -5 } 150) (exp32.getD i 0) (exp32.getD i 0 + 1) 127 = true := by decide +kernel
theorem table1024 : ∀ j : Nat, j < 32 →
    inside (expLong { m := (j : Int), r := 0, e := -10 } 150) (exp1024.getD j 0) (exp1024.getD j 0 + 1) 127 = true := by decide +kernel
/-- e^L for the number L in the table is 2, but for 2^-150. -/
theorem tableLog : inside (expLong { m := (logTwo : Int), r := 0, e := -192 } 180) (2 ^ 151 - 1) (2 ^ 151 + 1) 150 = true := by decide +kernel
theorem tableInverses : ∀ q : Nat, q < 10 → inverses.getD q 0 * fact (q + 2) ≤ 2 ^ 128 ∧
    2 ^ 128 ≤ (inverses.getD q 0 + 1) * fact (q + 2) := by decide +kernel

/-! ### Products of the upper halves -/

theorem high_nat (A B : Nat) : high A B * 2 ^ 128 ≤ A * B ∧ A * B < (high A B + 3) * 2 ^ 128 := by
  unfold high
  dsimp only
  have ha := Nat.div_add_mod A (2 ^ 64)
  have hb := Nat.div_add_mod B (2 ^ 64)
  have la := Nat.mod_lt A (Nat.two_pow_pos 64)
  have lb := Nat.mod_lt B (Nat.two_pow_pos 64)
  generalize A / 2 ^ 64 = a1 at *
  generalize A % 2 ^ 64 = a0 at *
  generalize B / 2 ^ 64 = b1 at *
  generalize B % 2 ^ 64 = b0 at *
  have l0 : a0 * b0 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' la lb
  have e : A * B = a1 * b1 * 2 ^ 128 + (a1 * b0 + a0 * b1) * 2 ^ 64 + a0 * b0 := by rw [← ha, ← hb]; grind
  rw [e]
  generalize a1 * b1 = x at *
  generalize a1 * b0 = y at *
  generalize a0 * b1 = z at *
  generalize a0 * b0 = w at *
  omega

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- h = 2^-n, the last digit of n behind the point -/
structure Unit (n : Nat) (h : K) : Prop where
  one : (2 : K) ^ n * h = 1
  pos : 0 < h
  small : h ≤ 1 / 1048576
abbrev Unit128 (h : K) : Prop := Unit 128 h

theorem unit_of {n : Nat} (l : 20 ≤ n) : Unit n ((2 : K) ^ (-(n : Nat) : Int)) := by
  have p := pow_pos (K := K) n
  have o : (2 : K) ^ n * 2 ^ (-(n : Nat) : Int) = 1 := by rw [Field.zpow_neg_natCast]; grind
  refine ⟨o, zpow_pos _, ?_⟩
  have z := zpow_mono (K := K) (show (-(n : Nat) : Int) ≤ -(20 : Nat) by omega)
  rw [Field.zpow_neg_natCast 2 20] at z
  grind
theorem unit128 : Unit128 ((2 : K) ^ (-(128 : Nat) : Int)) := unit_of (by decide)

/-- N / 2^128 -/
def val (h : K) (N : Nat) : K := ((N : Int) : K) * h

theorem val_mono {n : Nat} {h : K} (u : Unit n h) {N M : Nat} (l : N ≤ M) : val h N ≤ val h M :=
  OrderedRing.mul_le_mul_of_nonneg_right (le_cast (by omega)) (Std.le_of_lt u.pos)
theorem val_add (h : K) (N M : Nat) : val h (N + M) = val h N + val h M := by
  unfold val; rw [Int.natCast_add, Ring.intCast_add]; grind
theorem val_mul (h : K) (N M : Nat) : val h (N * M) = val h N * ((M : Int) : K) := by
  unfold val; rw [Int.natCast_mul, Ring.intCast_mul]; grind
theorem val_nonneg {n : Nat} {h : K} (u : Unit n h) (N : Nat) : 0 ≤ val h N := by
  have := val_mono u (Nat.zero_le N)
  unfold val at this ⊢
  rw [Int.natCast_zero, Ring.intCast_zero] at this; grind
theorem val_one (h : K) : val h 1 = h := by
  unfold val; rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one]; grind
theorem cast_nat_pow (n : Nat) : (((2 ^ n : Nat) : Int) : K) = 2 ^ n := by
  rw [Int.natCast_pow]; exact cast_pow n
theorem val_all {n : Nat} {h : K} (u : Unit n h) : val h (2 ^ n) = 1 := by
  unfold val; rw [cast_nat_pow]; exact u.one

/-- A product H of two numbers with n digits behind the point, too small by less than c units -/
theorem prod_near {n : Nat} {h : K} (u : Unit n h) {A B H c : Nat} (a : H * 2 ^ n ≤ A * B) (b : A * B < (H + c) * 2 ^ n) :
    val h A * val h B - ((c : Int) : K) * h ≤ val h H ∧ val h H ≤ val h A * val h B := by
  have p := Std.le_of_lt u.pos
  have a := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u a) p
  have b := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u (Nat.le_of_lt b)) p
  have o := u.one
  rw [val_mul, val_mul, cast_nat_pow] at a b
  rw [val_add, show val h c = ((c : Int) : K) * h from rfl] at b
  generalize ((c : Int) : K) = C at *
  have e : val h A * ((B : Int) : K) * h = val h A * val h B := by unfold val; grind
  rw [e] at a b
  generalize (2 : K) ^ n = N at *
  generalize val h H = c at *
  generalize val h A * val h B = d at *
  have q : c * N * h = c := by grind
  have q2 : (c + C * h) * N * h = c + C * h := by grind
  rw [q] at a; rw [q2] at b
  constructor <;> grind
theorem high_near {h : K} (u : Unit128 h) (A B : Nat) :
    val h A * val h B - 3 * h ≤ val h (high A B) ∧ val h (high A B) ≤ val h A * val h B := by
  have := prod_near u (high_nat A B).1 (high_nat A B).2
  rwa [show (((3 : Nat) : Int) : K) = 3 from Ring.intCast_ofNat 3] at this

/-! ### The series -/

/-- 1/q! + x/(q+1)! + ... with n + 1 terms. -/
def tail (x : K) (q : Nat) : Nat → K
  | 0 => 1 / ((fact q : Int) : K)
  | n + 1 => 1 / ((fact q : Int) : K) + x * tail x (q + 1) n

theorem fact_pos (q : Nat) : 0 < fact q := by
  induction q with
  | zero => decide
  | succ q ih => exact Nat.mul_pos (Nat.succ_pos q) ih
theorem cast_pos {n : Nat} (l : 0 < n) : (0 : K) < ((n : Int) : K) := by
  have := lt_cast (K := K) (show (0 : Int) < n by omega)
  rwa [Ring.intCast_zero] at this
theorem inv_le {a : K} (l : 1 ≤ a) : 0 ≤ 1 / a ∧ 1 / a ≤ 1 := by
  have p : 0 < a := by grind
  have e : 1 / a * a = 1 := by rw [Field.div_mul_cancel]; grind
  constructor <;> apply le_of_mul p <;> rw [e] <;> grind
theorem inv_fact (q : Nat) : 0 ≤ 1 / ((fact q : Int) : K) ∧ 1 / ((fact q : Int) : K) ≤ 1 := by
  have := le_cast (K := K) (show (1 : Int) ≤ fact q by have := fact_pos q; omega)
  rw [Ring.intCast_one] at this
  exact inv_le this

theorem tail_le {x : K} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 1024) (n : Nat) : ∀ q, 0 ≤ tail x q n ∧ tail x q n ≤ 2 := by
  induction n with
  | zero => intro q; have := inv_fact (K := K) q; unfold tail; constructor <;> grind
  | succ n ih =>
    intro q
    have a := inv_fact (K := K) q
    have b := ih (q + 1)
    have m := OrderedRing.mul_le_mul_of_nonneg_left b.2 x0
    have m0 := OrderedRing.mul_le_mul_of_nonneg_left b.1 x0
    unfold tail
    constructor <;> grind

/-- The number F of the table for 1/q!. -/
theorem inv_near {n : Nat} {h : K} (u : Unit n h) {F q : Nat} (a : F * fact q ≤ 2 ^ n) (b : 2 ^ n ≤ (F + 1) * fact q) :
    -h ≤ val h F - 1 / ((fact q : Int) : K) ∧ val h F - 1 / ((fact q : Int) : K) ≤ 0 := by
  have p := cast_pos (K := K) (fact_pos q)
  have a := val_mono u a
  have b := val_mono u b
  rw [val_all u, val_mul] at a b
  rw [val_add, val_one] at b
  generalize ((fact q : Int) : K) = f at *
  have e : 1 / f * f = 1 := by rw [Field.div_mul_cancel]; grind
  have r1 := le_of_mul (a := val h F) (b := 1 / f) p (by rw [e]; exact a)
  have r2 := le_of_mul (a := 1 / f) (b := val h F + h) p (by rw [e]; exact b)
  constructor <;> grind

theorem horner_near {h : K} (u : Unit128 h) (U : Nat) (x1 : val h U ≤ 1 / 1024) (l : List Nat) :
    ∀ q, l ≠ [] → (∀ i, i < l.length → l.getD i 0 * fact (q + i) ≤ 2 ^ 128 ∧ 2 ^ 128 ≤ (l.getD i 0 + 1) * fact (q + i)) →
      -(5 * h) ≤ val h (horner U l) - tail (val h U) q (l.length - 1) ∧ val h (horner U l) - tail (val h U) q (l.length - 1) ≤ 5 * h := by
  have first := fun F q => inv_near u (F := F) (q := q)
  have x0 := val_nonneg u U
  have hp := u.pos
  induction l with
  | nil => intro q c; exact absurd rfl c
  | cons F fs ih =>
    intro q _ t
    have t0 := t 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at t0
    have f := first F q t0.1 t0.2
    cases fs with
    | nil => simp only [horner, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, tail]; constructor <;> grind
    | cons G gs =>
      have r := ih (q + 1) (by simp) (fun i hi => by
        have := t (i + 1) (by simp only [List.length_cons] at *; omega)
        rw [List.getD_cons_succ] at this
        rwa [show q + 1 + i = q + (i + 1) by omega])
      have hn := high_near u (horner U (G :: gs)) U
      simp only [horner, List.length_cons, Nat.add_sub_cancel] at r hn ⊢
      rw [val_add, show tail (val h U) q (gs.length + 1) = 1 / ((fact q : Int) : K) + val h U * tail (val h U) (q + 1) gs.length from rfl]
      generalize tail (val h U) (q + 1) gs.length = y at *
      generalize val h U = x at *
      generalize horner U (G :: gs) = A at *
      have m1 := OrderedRing.mul_le_mul_of_nonneg_right r.1 x0
      have m2 := OrderedRing.mul_le_mul_of_nonneg_right r.2 x0
      have m3 := OrderedRing.mul_le_mul_of_nonneg_left x1 (Std.le_of_lt hp)
      generalize 1 / ((fact q : Int) : K) = c at *
      constructor <;> grind

/-- The terms of the series, as `series_near` has them. -/
theorem tail_sum (x : K) (n : Nat) : ∀ q, tail x q n = 1 / ((fact q : Int) : K) * (1 + sum (fun j => x / ((j : Int) : K)) q n) := by
  induction n with
  | zero => intro q; simp only [tail, sum]; grind
  | succ n ih =>
    intro q
    rw [show n + 1 = 1 + n by omega, sum_add, show 1 + n = n + 1 by omega]
    simp only [tail, sum, prod, Nat.add_zero]
    rw [ih]
    have a := cast_pos (K := K) (fact_pos q)
    have b := cast_pos (K := K) (Nat.succ_pos q)
    have f : ((fact (q + 1) : Int) : K) = (((q + 1 : Nat) : Int) : K) * ((fact q : Int) : K) := by
      rw [← Ring.intCast_mul, ← Int.natCast_mul]; rfl
    rw [f]
    generalize sum (fun j => x / ((j : Int) : K)) (q + 1) n = s
    generalize ((fact q : Int) : K) = c at *
    generalize (((q + 1 : Nat) : Int) : K) = d at *
    grind

theorem prod_fact (x : K) (n : Nat) : prod (fun j => x / ((j : Int) : K)) 0 n * ((fact n : Int) : K) = x ^ n := by
  induction n with
  | zero => simp only [prod, fact, Semiring.pow_zero]; rw [show (((1 : Nat) : Int) : K) = 1 from Ring.intCast_one]; grind
  | succ n ih =>
    have b := cast_pos (K := K) (Nat.succ_pos n)
    have f : ((fact (n + 1) : Int) : K) = (((n + 1 : Nat) : Int) : K) * ((fact n : Int) : K) := by
      rw [← Ring.intCast_mul, ← Int.natCast_mul]; rfl
    simp only [prod, Nat.zero_add]
    rw [f, Semiring.pow_succ, ← ih]
    generalize prod (fun j => x / ((j : Int) : K)) 0 n = s
    generalize ((fact n : Int) : K) = c at *
    generalize (((n + 1 : Nat) : Int) : K) = d at *
    grind

theorem pow_le {x y : K} (x0 : 0 ≤ x) (l : x ≤ y) (n : Nat) : 0 ≤ x ^ n ∧ x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; constructor <;> grind
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    have a := OrderedRing.mul_le_mul_of_nonneg_right ih.2 x0
    have b := OrderedRing.mul_le_mul_of_nonneg_left l (show 0 ≤ y ^ n by grind)
    have c := OrderedRing.mul_le_mul_of_nonneg_right ih.1 x0
    constructor <;> grind

/-- e^x is 1 + x + x^2 (1/2! + ... + x^9/11!), but for 2^-128. -/
theorem series_quick {e : K → K} (he : IsExp e) {h : K} (u : Unit128 h) {x : K} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 1024) :
    -h ≤ e x - (1 + (x + x * x * tail x 2 9)) ∧ e x - (1 + (x + x * x * tail x 2 9)) ≤ h := by
  have p := prod_fact x 11
  have q := pow_le x0 x1 11
  rw [← p] at q
  have f : ((fact 11 : Int) : K) = 39916800 := by
    rw [show fact 11 = 39916800 by decide]; exact Ring.intCast_ofNat 39916800
  rw [f] at q
  have o := u.one
  have s := series_near he (x := x) (n := 11) (t := h) (by grind) (by grind) (by omega) (by grind) (by grind)
  have o1 : (((0 + 0 + 1 : Nat) : Int) : K) = 1 := Ring.intCast_one
  have o2 : (((0 + 1 + 1 : Nat) : Int) : K) = 2 := Ring.intCast_ofNat 2
  have p2 : prod (fun j => x / ((j : Int) : K)) 0 2 = x * x / 2 := by simp only [prod]; rw [o1, o2]; grind
  have s2 : sum (fun j => x / ((j : Int) : K)) 0 2 = x + x * x / 2 := by simp only [sum, prod]; rw [o1, o2]; grind
  rw [show (11 : Nat) = 2 + 9 by rfl, sum_add, p2, s2, Nat.zero_add] at s
  rw [tail_sum, show ((fact 2 : Int) : K) = 2 from Ring.intCast_ofNat 2]
  generalize sum (fun j => x / ((j : Int) : K)) 2 9 = z at *
  constructor <;> grind

/-! ### e^t -/

theorem inside_exp {e : K → K} (he : IsExp e) {m k p : Int} (hp : 0 < p) {a b s : Nat}
    (t : inside (expLong { m := m, r := 0, e := k } p) a b s = true) :
    ((a : Int) : K) ≤ e ((m : K) * 2 ^ k) * 2 ^ s ∧ e ((m : K) * 2 ^ k) * 2 ^ s ≤ ((b : Int) : K) := by
  unfold inside at t
  split at t
  · next c hc =>
    have t := _root_.of_decide_eq_true t
    obtain ⟨t0, t1, t2, t3⟩ := t
    have hv := expLong_sound he hp point hc
    unfold Holds at hv
    obtain ⟨n, hn⟩ : ∃ n : Nat, c.e = n - (400 : Nat) := ⟨(c.e + 400).toNat, by omega⟩
    rw [show (c.e + 400).toNat = n by omega] at t1 t2
    have t1 := le_cast (K := K) t1
    have t2 := le_cast (K := K) t2
    rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, cast_pow] at t1 t2
    have pw : (2 : K) ^ c.e * 2 ^ (400 : Nat) = 2 ^ n := by
      rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, hn, ← Field.zpow_natCast]; congr 1; omega
    have p400 := Std.le_of_lt (pow_pos (K := K) 400)
    have v1 := OrderedRing.mul_le_mul_of_nonneg_right hv.1 p400
    have v2 := OrderedRing.mul_le_mul_of_nonneg_right hv.2 p400
    rw [Semiring.mul_assoc, pw] at v1 v2
    have sp : (2 : K) ^ 400 = 2 ^ s * 2 ^ (400 - s) := by rw [← Semiring.pow_add]; congr 1; omega
    rw [sp, ← Semiring.mul_assoc] at v1 v2
    constructor <;> apply le_of_mul (pow_pos (K := K) (400 - s))
    · exact Std.le_trans t1 v1
    · exact Std.le_trans v2 t2
  · cases t

theorem sizes : (∀ i : Nat, i < 23 → exp32.getD i 0 ≤ 2 ^ 128) ∧ (∀ j : Nat, j < 32 → exp1024.getD j 0 * 10 ≤ 11 * 2 ^ 127) := by decide +kernel

theorem part_near {e : K → K} (he : IsExp e) {h : K} (u : Unit128 h) {T : Nat} (ht : T < 23 * 2 ^ 123) :
    -(50 * h) ≤ 4 * val h (expPart T) - e (val h T) ∧ 4 * val h (expPart T) - e (val h T) ≤ 50 * h ∧ 0 ≤ e (val h T) ∧ e (val h T) ≤ 5 / 2 := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have i1 : T / 2 ^ 123 < 23 := by omega
  have j1 : T / 2 ^ 118 % 32 < 32 := by omega
  have ts : T = T / 2 ^ 123 * 2 ^ 123 + T / 2 ^ 118 % 32 * 2 ^ 118 + T % 2 ^ 118 := by omega
  have u1 : T % 2 ^ 118 ≤ 2 ^ 118 := by omega
  have a := inside_exp he (by omega) (table32 _ i1)
  have b := inside_exp he (by omega) (table1024 _ j1)
  have sa := val_mono u (sizes.1 _ i1)
  have sb := val_mono u (sizes.2 _ j1)
  have vt : val h T = ((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int) + val h (T % 2 ^ 118) := by
    have c5 : (2 : K) ^ (-5 : Int) = 2 ^ 123 * h := by rw [show (-5 : Int) = -(5 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    have c10 : (2 : K) ^ (-10 : Int) = 2 ^ 118 * h := by rw [show (-10 : Int) = -(10 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c5, c10]
    conv => lhs; rw [ts]
    rw [val_add, val_add, val_mul, val_mul, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  have x0 := val_nonneg u (T % 2 ^ 118)
  have x1 := val_mono u u1
  have x1 : val h (T % 2 ^ 118) ≤ 1 / 1024 := by
    unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  rw [vt, he.add, he.add]
  have ser := series_quick he u x0 x1
  have hor := horner_near u (T % 2 ^ 118) x1 inverses 2 (by decide) (fun i hi => by
    rw [Nat.add_comm 2 i]; exact tableInverses i hi)
  rw [show inverses.length - 1 = 9 by rfl] at hor
  have tl := tail_le x0 x1 9 2
  have half : tail (val h (T % 2 ^ 118)) 2 9 ≤ 1 := by
    have := tail_le x0 x1 8 3
    have m := OrderedRing.mul_le_mul_of_nonneg_left this.2 x0
    rw [show tail (val h (T % 2 ^ 118)) 2 9 = 1 / ((fact 2 : Int) : K) + val h (T % 2 ^ 118) * tail (val h (T % 2 ^ 118)) 3 8 from rfl,
      show ((fact 2 : Int) : K) = 2 from Ring.intCast_ofNat 2]
    grind
  unfold expPart
  dsimp only
  generalize e (((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int)) = e1 at *
  generalize e (((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = e2 at *
  generalize exp32.getD (T / 2 ^ 123) 0 = A at *
  generalize exp1024.getD (T / 2 ^ 118 % 32) 0 = B at *
  generalize T % 2 ^ 118 = U at *
  generalize horner U inverses = H at *
  have n1 := high_near u U U
  have n2 := high_near u (high U U) H
  have n3 := high_near u A B
  generalize high U U = S at *
  generalize high S H = W at *
  generalize high A B = E at *
  have n4 := high_near u E (U + W)
  generalize high E (U + W) = Q at *
  rw [val_add]
  rw [val_add] at n4
  have E0 := val_nonneg u E
  have S0 := val_nonneg u S
  have H0 := val_nonneg u H
  have A0 := val_nonneg u A
  have B0 := val_nonneg u B
  -- the tables
  have hh : (2 : K) ^ 127 * h = 1 / 2 := by grind
  have a1 : 2 * val h A ≤ e1 ∧ e1 ≤ 2 * val h A + 2 * h := by
    have p := Std.le_of_lt hp
    have a1 := OrderedRing.mul_le_mul_of_nonneg_right a.1 p
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right a.2 p
    rw [show ((A + 1 : Nat) : Int) = (A : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one, Semiring.mul_assoc, hh] at a2
    rw [Semiring.mul_assoc, hh] at a1
    unfold val; constructor <;> grind
  have b1 : 2 * val h B ≤ e2 ∧ e2 ≤ 2 * val h B + 2 * h := by
    have p := Std.le_of_lt hp
    have a1 := OrderedRing.mul_le_mul_of_nonneg_right b.1 p
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right b.2 p
    rw [show ((B + 1 : Nat) : Int) = (B : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one, Semiring.mul_assoc, hh] at a2
    rw [Semiring.mul_assoc, hh] at a1
    unfold val; constructor <;> grind
  have sa : val h A ≤ 1 := by rwa [val_all u] at sa
  have sb : val h B ≤ 11 / 20 := by
    rw [val_mul, Nat.mul_comm 11, val_mul, show ((10 : Nat) : Int) = 10 by rfl, show ((11 : Nat) : Int) = 11 by rfl] at sb
    rw [show ((10 : Int) : K) = 10 from Ring.intCast_ofNat 10, show ((11 : Int) : K) = 11 from Ring.intCast_ofNat 11] at sb
    have : val h (2 ^ 127) = 1 / 2 := by unfold val; rw [cast_nat_pow]; grind
    rw [this] at sb; grind
  clear a b vt ts ht i1 j1 u1
  generalize val h U = x at *
  generalize val h S = s at *
  generalize val h H = y at *
  generalize val h W = w at *
  generalize val h A = α at *
  generalize val h B = β at *
  generalize val h E = ε at *
  generalize val h Q = q at *
  generalize tail x 2 9 = z at *
  generalize e x = ex at *
  -- g
  have g1 : -(7 * h) ≤ w - x * x * z ∧ w - x * x * z ≤ h := by
    have xx := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
    have m1 := OrderedRing.mul_le_mul_of_nonneg_right n1.1 H0
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right n1.2 H0
    have x2 : 0 ≤ x * x := OrderedRing.mul_nonneg x0 x0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left hor.1 x2
    have m4 := OrderedRing.mul_le_mul_of_nonneg_left hor.2 x2
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show x * x ≤ 1 / 1048576 by grind) (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ 1 + 5 * h by grind) (Std.le_of_lt hp)
    have m7 := OrderedRing.mul_le_mul_of_nonneg_left hs (Std.le_of_lt hp)
    constructor <;> grind
  have g2 : 0 ≤ x * x * z ∧ x * x * z ≤ 1 / 1024 := by
    have xx := OrderedRing.mul_le_mul_of_nonneg_left x1 x0
    have x2 : 0 ≤ x * x := OrderedRing.mul_nonneg x0 x0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left half x2
    have m4 := OrderedRing.mul_nonneg x2 tl.1
    constructor <;> grind
  generalize x * x * z = r at *
  -- the product of the two tables
  have p1 : -(19 * h) ≤ 4 * ε - e1 * e2 ∧ 4 * ε - e1 * e2 ≤ 0 ∧ 0 ≤ e1 * e2 ∧ e1 * e2 ≤ 23 / 10 := by
    have e10 : 0 ≤ e1 := by grind
    have e20 : 0 ≤ e2 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left b1.1 (show 0 ≤ 2 * α by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right a1.1 e20
    have m3 := OrderedRing.mul_le_mul_of_nonneg_right a1.2 e20
    have m4 := OrderedRing.mul_le_mul_of_nonneg_left b1.2 (show 0 ≤ 2 * α + 2 * h by grind)
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right sa (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right sb (Std.le_of_lt hp)
    have m7 := OrderedRing.mul_le_mul_of_nonneg_left hs (Std.le_of_lt hp)
    have m8 := OrderedRing.mul_le_mul_of_nonneg_left sb A0
    have m9 := OrderedRing.mul_nonneg e10 e20
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  generalize e1 * e2 = P at *
  -- all together
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left (show x + w ≤ x + r + h by grind) E0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r - 7 * h ≤ x + w by grind) E0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right (show 4 * ε ≤ P by grind) (show 0 ≤ x + r by grind)
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right (show P - 19 * h ≤ 4 * ε by grind) (show 0 ≤ x + r by grind)
  have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show 4 * ε ≤ 23 / 10 by grind) (Std.le_of_lt hp)
  have m6 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r ≤ 1 / 512 by grind) (Std.le_of_lt hp)
  have m7 := OrderedRing.mul_le_mul_of_nonneg_left (show ex ≤ 1 + (x + r) + h by grind) p1.2.2.1
  have m8 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 + (x + r) - h ≤ ex by grind) p1.2.2.1
  have m9 := OrderedRing.mul_le_mul_of_nonneg_right p1.2.2.2 (Std.le_of_lt hp)
  have m10 := OrderedRing.mul_le_mul_of_nonneg_left (show x + r ≤ 1 / 512 by grind) p1.2.2.1
  have m11 := OrderedRing.mul_nonneg p1.2.2.1 (show 0 ≤ ex by grind)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ### The reduction by log 2 -/

/-- log 2, as in the table -/
def tableL : K := ((logTwo : Int) : K) * 2 ^ (-192 : Int)

/-- e^L is 2, but for a factor 1 +- 2^-23 h. -/
def IsTwo (e : K → K) (h L : K) : Prop := 2 * (1 - h / 8388608) ≤ e L ∧ e L ≤ 2 * (1 + h / 8388608)

theorem table_log {e : K → K} (he : IsExp e) {h : K} (u : Unit128 h) : IsTwo e h tableL := by
  have t := inside_exp he (by omega) tableLog
  have o := u.one
  unfold tableL IsTwo
  generalize e (((logTwo : Int) : K) * 2 ^ (-192 : Int)) = y at *
  rw [show ((2 ^ 151 - 1 : Nat) : Int) = 2 ^ 151 - 1 by decide, show ((2 ^ 151 + 1 : Nat) : Int) = 2 ^ 151 + 1 by decide,
    Ring.intCast_sub, Ring.intCast_add, Ring.intCast_one, cast_pow] at t
  have p := pow_pos (K := K) 150
  have q : h / 8388608 * 2 ^ 151 = 1 := by grind
  constructor <;> apply le_of_mul p <;> grind

/-- e^(n log 2) = 2^n, but for a factor 1 +- h, where L is the log 2 of a table. -/
theorem pow_near {e : K → K} (he : IsExp e) {b : Nat} {h L : K} (u : Unit b h) (two : IsTwo e h L) : ∀ n : Nat, n ≤ 2 ^ 22 →
    2 ^ n * (1 - ((n : Int) : K) * (h / 4194304)) ≤ e (((n : Int) : K) * L) ∧
    e (((n : Int) : K) * L) ≤ 2 ^ n * (1 + ((n : Int) : K) * (h / 4194304)) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show (0 : K) * L = 0 by grind, exp_zero he]
    constructor <;> grind
  | succ n ih =>
    intro l
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := two
    have hp := u.pos
    have hs := u.small
    have nl := le_cast (K := K) (show (n : Int) ≤ 4194304 by omega)
    rw [show ((4194304 : Int) : K) = 4194304 from Ring.intCast_ofNat 4194304] at nl
    have n0 := le_cast (K := K) (show (0 : Int) ≤ n by omega)
    rw [Ring.intCast_zero] at n0
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one,
      show (((n : Int) : K) + 1) * L = ((n : Int) : K) * L + L by grind, he.add, Semiring.pow_succ]
    have p := pow_pos (K := K) n
    generalize (2 : K) ^ n = N at *
    generalize e (((n : Int) : K) * L) = y at *
    generalize e L = z at *
    generalize ((n : Int) : K) = v at *
    have dp : 0 < h / 8388608 := by grind
    rw [show h / 4194304 = 2 * (h / 8388608) by grind] at *
    have hd : 8388608 * (h / 8388608) = h := by grind
    generalize h / 8388608 = δ at *
    have nd := OrderedRing.mul_nonneg (Std.le_of_lt p) (Std.le_of_lt dp)
    have vd := OrderedRing.mul_le_mul_of_nonneg_right nl (Std.le_of_lt dp)
    have v1 : v * (2 * δ) ≤ 1 := by grind
    have v0 : 0 ≤ v * (2 * δ) := OrderedRing.mul_nonneg n0 (by grind)
    rw [show (v + 1) * (2 * δ) = v * (2 * δ) + 2 * δ by grind]
    generalize v * (2 * δ) = w at *
    have d1 : δ ≤ 1 := by grind
    have m0 := OrderedRing.mul_nonneg (Std.le_of_lt p) (show 0 ≤ 1 - w by grind)
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left c (show 0 ≤ y by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right a (show 0 ≤ 2 * (1 - δ) by grind)
    have m3 := OrderedRing.mul_le_mul_of_nonneg_left d (show 0 ≤ y by grind)
    have m4 := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ 2 * (1 + δ) by grind)
    have w1 := OrderedRing.mul_nonneg v0 (Std.le_of_lt dp)
    have w2 := OrderedRing.mul_le_mul_of_nonneg_right v1 (Std.le_of_lt dp)
    have w3 := OrderedRing.mul_nonneg (Std.le_of_lt p) w1
    have w4 := OrderedRing.mul_le_mul_of_nonneg_left w2 (Std.le_of_lt p)
    constructor <;> grind

/-- The same for a whole number k. -/
theorem powers_near {e : K → K} (he : IsExp e) {b : Nat} {h L : K} (u : Unit b h) (two : IsTwo e h L) (k : Int) (l : k.natAbs ≤ 2 ^ 22) :
    2 ^ k * (1 - 2 * h) ≤ e ((k : K) * L) ∧ e ((k : K) * L) ≤ 2 ^ k * (1 + 2 * h) := by
  have hp := u.pos
  have hs := u.small
  obtain ⟨a, b⟩ := pow_near he u two k.natAbs l
  have nl := le_cast (K := K) (show (k.natAbs : Int) ≤ 4194304 by omega)
  rw [show ((4194304 : Int) : K) = 4194304 from Ring.intCast_ofNat 4194304] at nl
  have vd := OrderedRing.mul_le_mul_of_nonneg_right nl (show 0 ≤ h / 4194304 by grind)
  rw [show (4194304 : K) * (h / 4194304) = h by grind] at vd
  have p := pow_pos (K := K) k.natAbs
  have a := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (show 1 - h ≤ 1 - ((k.natAbs : Int) : K) * (h / 4194304) by grind) (Std.le_of_lt p)) a
  have b := Std.le_trans b (OrderedRing.mul_le_mul_of_nonneg_left (show 1 + ((k.natAbs : Int) : K) * (h / 4194304) ≤ 1 + h by grind) (Std.le_of_lt p))
  clear nl vd
  generalize hn : k.natAbs = n at *
  rcases Int.natAbs_eq k with c | c <;> rw [hn] at c <;> subst c
  · rw [Field.zpow_natCast]
    have := OrderedRing.mul_nonneg (Std.le_of_lt p) (Std.le_of_lt hp)
    constructor <;> grind
  · have i : e (((n : Int) : K) * L) * e (((-(n : Int) : Int) : K) * L) = 1 := by
      rw [← he.add, Ring.intCast_neg, show ((n : Int) : K) * L + -((n : Int) : K) * L = 0 by grind, exp_zero he]
    have q := zpow_pos (K := K) (-(n : Int))
    have pq : (2 : K) ^ n * 2 ^ (-(n : Int)) = 1 := by rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, Int.add_right_neg, Field.zpow_zero]
    generalize e (((-(n : Int) : Int) : K) * L) = y at *
    generalize e (((n : Int) : K) * L) = z at *
    generalize (2 : K) ^ (-(n : Int)) = Q at *
    generalize (2 : K) ^ n = N at *
    -- y = Q w with w (z Q) = 1, and z Q is near 1
    have a := OrderedRing.mul_le_mul_of_nonneg_right a (Std.le_of_lt q)
    have b := OrderedRing.mul_le_mul_of_nonneg_right b (Std.le_of_lt q)
    rw [show N * (1 - h) * Q = 1 - h by grind] at a
    rw [show N * (1 + h) * Q = 1 + h by grind] at b
    have r : (z * Q) * (y * N) = 1 := by grind
    have yy : y = Q * (y * N) := by grind
    rw [yy]
    generalize y * N = w at *
    generalize z * Q = s at *
    have w0 : 0 ≤ w := by
      apply Classical.byContradiction
      intro c
      have := OrderedRing.mul_le_mul_of_nonneg_left (show w ≤ 0 by grind) (show 0 ≤ s by grind)
      grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_right a w0
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right b w0
    have m3 := OrderedRing.mul_le_mul_of_nonneg_right hs w0
    have w2 : w ≤ 2 := by grind
    have m4 := OrderedRing.mul_le_mul_of_nonneg_right w2 (Std.le_of_lt hp)
    have w3 : w ≤ 1 + 2 * h := by grind
    have m5 := OrderedRing.mul_le_mul_of_nonneg_right w3 (Std.le_of_lt hp)
    have m6 := OrderedRing.mul_le_mul_of_nonneg_right hs (Std.le_of_lt hp)
    constructor <;> apply OrderedRing.mul_le_mul_of_nonneg_left _ (Std.le_of_lt q) <;> grind

theorem zpow_near {e : K → K} (he : IsExp e) {h : K} (u : Unit128 h) (k : Int) (l : k.natAbs ≤ 2 ^ 22) :
    2 ^ k * (1 - 2 * h) ≤ e ((k : K) * tableL) ∧ e ((k : K) * tableL) ≤ 2 ^ k * (1 + 2 * h) := powers_near he u (table_log he u) k l

theorem reduced_near {h : K} (u : Unit128 h) {V : Nat} (lv : V < 2 ^ 148) {neg : Bool} {t : Nat} {k : Int} (r : reduced V neg = some (t, k)) :
    k.natAbs ≤ 2 ^ 22 ∧ -h ≤ (if neg then -val h V else val h V) - ((k : K) * tableL + val h t) ∧
    (if neg then -val h V else val h V) - ((k : K) * tableL + val h t) ≤ 2 * h := by
  unfold reduced at r
  dsimp only at r
  have kl : V / 2 ^ 88 * 0xb8aa3b295c17f0bb / 2 ^ 103 < 2 ^ 21 := by omega
  generalize V / 2 ^ 88 * 0xb8aa3b295c17f0bb / 2 ^ 103 = n at *
  have o := u.one
  have hp := u.pos
  have tl : (tableL : K) * 2 ^ 64 = val h logTwo := by
    unfold tableL val
    have : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(128 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(128 : Nat) : Int) * 2 ^ 128 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    rw [Semiring.mul_assoc, this]
  have cutoff : ∀ M : Nat, val h (M / 2 ^ 64) * 2 ^ 64 ≤ val h M ∧ val h M ≤ (val h (M / 2 ^ 64) + h) * 2 ^ 64 := by
    intro M
    have a := val_mono u (Nat.div_mul_le_self M (2 ^ 64))
    have b := val_mono u (show M ≤ (M / 2 ^ 64 + 1) * 2 ^ 64 by omega)
    rw [val_mul, cast_nat_pow] at a b
    rw [val_add, val_one] at b
    exact ⟨a, b⟩
  have p := pow_pos (K := K) 64
  have c1 := cutoff (n * logTwo)
  rw [Nat.mul_comm n logTwo, val_mul, ← tl] at c1
  have c2 := cutoff logTwo
  rw [← tl] at c2
  rw [Nat.mul_comm n logTwo] at r
  generalize logTwo * n / 2 ^ 64 = H at *
  generalize logTwo / 2 ^ 64 = l0 at *
  have c1 : val h H ≤ ((n : Int) : K) * tableL ∧ ((n : Int) : K) * tableL ≤ val h H + h := by
    constructor <;> apply le_of_mul p <;> grind
  have c2 : val h l0 ≤ tableL ∧ tableL ≤ val h l0 + h := by
    constructor <;> apply le_of_mul p
    · exact c2.1
    · exact c2.2
  split at r
  · next g =>
    have hv : val h V = val h H + val h (V - H) := by rw [← val_add]; congr 1; omega
    split at r
    · next ng =>
      split at r
      · next g2 =>
        cases r
        have hl : val h l0 = val h (V - H) + val h (l0 - (V - H)) := by rw [← val_add]; congr 1; omega
        refine ⟨by omega, ?_⟩
        rw [ng, Ring.intCast_sub, Ring.intCast_neg, Ring.intCast_one]
        simp only [ite_true]
        constructor <;> grind
      · cases r
    · next ng =>
      cases r
      refine ⟨by omega, ?_⟩
      simp only [ng]
      constructor <;> grind
  · cases r

/-! ### e^x -/

theorem middle_near {e : K → K} (he : IsExp e) {x z : Ball} {p : Int} (r : quickMiddle x p = some z) :
    Holds (e ((x.m : K) * 2 ^ x.e)) z := by
  unfold quickMiddle at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, -, lx⟩ := g
  have u := unit128 (K := K)
  generalize (2 : K) ^ (-(128 : Nat) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  split at r
  case h_2 => cases r
  next t k hr =>
  split at r
  case isFalse => cases r
  next ht =>
  cases r
  have l1 : 1 ≤ len x.m.natAbs := by unfold len; split <;> omega
  have lv : shift x.m.natAbs (x.e + 128) < 2 ^ 148 := by
    have l := lt_len x.m.natAbs
    unfold shift
    split
    · have : x.m.natAbs * 2 ^ (x.e + 128).toNat < 2 ^ (len x.m.natAbs).toNat * 2 ^ (x.e + 128).toNat :=
        Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at this
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))
  have sn := shift_near (K := K) x.m.natAbs (x.e + 128)
  generalize shift x.m.natAbs (x.e + 128) = V at *
  obtain ⟨kl, d1, d2⟩ := reduced_near u lv hr
  obtain ⟨p1, p2, p3, p4⟩ := part_near he u ht
  obtain ⟨z1, z2⟩ := zpow_near he u k kl
  -- the middle, and what the reduction left of it
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + 128) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, show ((2 : K) ^ (128 : Int)) = 2 ^ (128 : Nat) from Field.zpow_natCast 2 128]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sn.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sn.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  have vv : ((V : Int) : K) * h = val h V := rfl
  rw [vv] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have dd : ∃ d : K, (x.m : K) * 2 ^ x.e = (k : K) * tableL + val h t + d ∧ -(3 * h) ≤ d ∧ d ≤ 3 * h := by
    refine ⟨(x.m : K) * 2 ^ x.e - ((k : K) * tableL + val h t), by grind, ?_⟩
    by_cases n : x.m < 0
    · simp only [n, decide_true, ite_true] at d1 d2
      rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg] at s1 s2
      constructor <;> grind
    · simp only [n, decide_false] at d1 d2
      rw [show (x.m.natAbs : Int) = x.m by omega] at s1 s2
      constructor <;> grind
  obtain ⟨d, xd, e1, e2⟩ := dd
  have ed := exp_small he e1 e2 (by grind)
  rw [xd, he.add, he.add]
  clear xd e1 e2 s1 s2 ax vv sn d1 d2 hr
  have q := zpow_pos (K := K) k
  unfold Holds
  dsimp only
  have w : ∀ n : Int, (n : K) * 2 ^ (k - 126) = 2 ^ k * (4 * ((n : K) * h)) := by
    intro n
    have c := Field.zpow_add two_ne (a := (2 : K)) (k - 126) 126
    rw [show k - 126 + 126 = k by omega, show ((2 : K) ^ (126 : Int)) = 2 ^ (126 : Nat) from Field.zpow_natCast 2 126] at c
    rw [c]; grind
  rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((20 : Nat) : Int) : K) = 20 from Ring.intCast_ofNat 20]
  have vp : ((expPart t : Int) : K) * h = val h (expPart t) := rfl
  rw [show (((expPart t : Int) : K) - 20) * h = val h (expPart t) - 20 * h by rw [← vp]; grind,
    show (((expPart t : Int) : K) + 20) * h = val h (expPart t) + 20 * h by rw [← vp]; grind]
  generalize val h (expPart t) = P at *
  generalize e (val h t) = E at *
  generalize e d = D at *
  generalize e ((k : K) * tableL) = Z at *
  generalize (2 : K) ^ k = Q at *
  -- Z E D near Q E
  have m1 := OrderedRing.mul_le_mul_of_nonneg_right p4 (Std.le_of_lt hp)
  have m2 := OrderedRing.mul_nonneg p3 (Std.le_of_lt hp)
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right hs m2
  have m4 := OrderedRing.mul_nonneg m2 (Std.le_of_lt hp)
  have ED1 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - 6 * h ≤ D by grind) p3
  have ED2 := OrderedRing.mul_le_mul_of_nonneg_left (show D ≤ 1 + 6 * h by grind) p3
  have ED0 := OrderedRing.mul_nonneg p3 (show 0 ≤ D by grind)
  have hED := OrderedRing.mul_le_mul_of_nonneg_right ED2 (Std.le_of_lt hp)
  rw [Semiring.mul_assoc Z E D]
  have a := OrderedRing.mul_le_mul_of_nonneg_right z1 ED0
  have b := OrderedRing.mul_le_mul_of_nonneg_right z2 ED0
  rw [Semiring.mul_assoc] at a b
  constructor
  · refine Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q)) a
    grind
  · refine Std.le_trans b (OrderedRing.mul_le_mul_of_nonneg_left ?_ (Std.le_of_lt q))
    grind

end

/-! ### 128 bits are enough -/

theorem high_le {A B b : Nat} (l : B ≤ b) : high A B * 2 ^ 128 ≤ A * b :=
  Nat.le_trans (high_nat A B).1 (Nat.mul_le_mul_left A l)

/-- Every sum of the series, on the way too: `horner u l` is one of them for each end l of the list. -/
theorem horner_fits {u : Nat} (hu : u ≤ 2 ^ 118) : ∀ l : List Nat, (∀ f ∈ l, f ≤ 2 ^ 127) → horner u l < 2 ^ 127 + 2 ^ 118 := by
  intro l
  induction l with
  | nil => intro _; unfold horner; decide
  | cons f fs ih =>
    intro h
    have hf := h f (List.mem_cons_self ..)
    have hr := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    cases fs with
    | nil => unfold horner; omega
    | cons g gs =>
      unfold horner
      have := high_le (A := horner u (g :: gs)) hu
      omega

/-- The numbers of `expPart` t, for t < 23/32: the sums of the series, g, the product of the two tables, and e^t itself. -/
theorem quick_fits {T : Nat} (ht : T < 23 * 2 ^ 123) :
    let u := T % 2 ^ 118
    let g := u + high (high u u) (horner u inverses)
    let e := high (exp32.getD (T / 2 ^ 123) 0) (exp1024.getD (T / 2 ^ 118 % 32) 0)
    (∀ k, horner u (inverses.drop k) < 2 ^ 128) ∧ g < 2 ^ 128 ∧ e < 2 ^ 128 ∧ expPart T < 2 ^ 128 := by
  have hu : T % 2 ^ 118 ≤ 2 ^ 118 := by omega
  have hi : ∀ f ∈ inverses, f ≤ 2 ^ 127 := by decide
  have a := horner_fits hu inverses hi
  have s := high_le (A := T % 2 ^ 118) hu
  have g := high_le (A := high (T % 2 ^ 118) (T % 2 ^ 118)) (Nat.le_of_lt a)
  have ta := sizes.1 (T / 2 ^ 123) (by omega)
  have tb := sizes.2 (T / 2 ^ 118 % 32) (by omega)
  have e := high_nat (exp32.getD (T / 2 ^ 123) 0) (exp1024.getD (T / 2 ^ 118 % 32) 0)
  have e := Nat.le_trans e.1 (Nat.mul_le_mul_right _ ta)
  dsimp only
  unfold expPart
  dsimp only
  generalize high (T % 2 ^ 118) (T % 2 ^ 118) = S at *
  generalize high S (horner (T % 2 ^ 118) inverses) = G at *
  generalize high (exp32.getD (T / 2 ^ 123) 0) (exp1024.getD (T / 2 ^ 118 % 32) 0) = P at *
  have q := high_le (A := P) (show T % 2 ^ 118 + G ≤ 2 ^ 119 by omega)
  refine ⟨fun k => Nat.lt_trans (horner_fits hu _ (fun f hf => hi f (List.mem_of_mem_drop hf))) (by decide), by omega, by omega, by omega⟩

end Edoxa.Ball
