/-
`sin` and `cos` of `precise` for up to 112 bits (edoxac/runtime/quick.h), and `sin` and `cos` for all.

x = k pi/2 +- t with t at most a little more than pi/4, and t = i/32 + j/1024 + u with u < 2^-10. Sines and cosines of i/32 and j/1024 stand in tables,
sin u is a sum of 5 terms, and cos u = 1 - 2 sin^2 (u/2). As in Quick.lean, all is computed with whole numbers, 128 bits behind the point.

* `trig32`, `trig1024`   each number of the tables is right: the kernel computes it again with `sinCosLong`, which is proved
* `tableTurn`      the number of the table for a quarter turn has a sine near 1 and a cosine near 0. That is all we need of pi
* `sinSmall_near`  sin u
* `trigPart_near`  sin t and cos t
* `turns`          k quarter turns
* `trig_near`      sin x and cos x for the middle of a ball
* `sinCos_sound`, `sin_sound`, `cos_sound`   **if x is in the ball a, and `sin` (`cos`) of a gives a ball, then sin x (cos x) is in it**
* `trig_fits`      nothing is longer than the 128 bits it has in the runtime, and no difference is negative
-/
import EdoxaProofs.Quick
import EdoxaProofs.Trig
namespace Edoxa.Ball
open Lean.Grind

/-! ### The model -/

/-- sin (i/32) * 2^127 -/
def sin32 : List Nat := [
  0x00000000000000000000000000000000, 0x03ffd555dddd0dd195fc826eda8f232a, 0x07feaabbbb53b6ad2e92cd97b496a565,
  0x0bfb808192a8720d7e168c00280d0803, 0x0ff5577743771ae5034d43390fc4fc2d, 0x13eb312c5d66cb51f599ad9b2e43eaca,
  0x17dc102fbaf2b515ab50e23c97c2b12c, 0x1bc6f84edc6199670695a9ec32ac1722, 0x1faaeed4f31576ba89debdc7351e8b1a,
  0x2386fac98d70eca303b7f06e7fa3ff18, 0x275a252ed3a7b00103d550487839a714, 0x2b23793f45eb2e5f1d2eb0ff832b9148,
  0x2ee204aaec8427a454a33ad124c6f2ec, 0x3294d7d3ea8d894b18f60cbe05420508, 0x363b060a642c2d28ede9a33057362956,
  0x39d3a5c7a94a3db40dd7b494759fd810, 0x3d5dd0e8960bdfd0ec9786c9fb06f6cc, 0x40d8a4e71a6552d273287c684fea6b55,
  0x44434312da70edd91899880998112939, 0x479cd0c8d95d309151fd27a0ead1ffea, 0x4ae477aa21087605c8e24de95504f428,
  0x4e1965d158a0ab778292b627c2bcc8e5, 0x513ace073ce1aac1293e195aafaa02e0, 0x5447e7f5ecd46ea3f179e3b77cf121cc,
  0x573ff05afe3c3596cb370eb578a05244, 0x5a2229384d2cba9482c89bb2a1a52ce8]
/-- cos (i/32) * 2^127 -/
def cos32 : List Nat := [
  0x80000000000000000000000000000000, 0x7ff00055549f4ac4abb6d2764a4a37dc, 0x7fc0055527d34d328387b99426f10adc,
  0x7f701afdf9ae6d31902b535f8db5946f, 0x7f005549f56f4db68f35094efb78c672, 0x7e70d029f310a1c5b6b063b74622df85,
  0x7dc1af7e7b386e96737f3c9234bf7509, 0x7cf31f0ecf45b7b79714b5d72daf6ce0, 0x7c05527df7ba85d3c1e99e5cafca7c52,
  0x7af8853ddbbe9efd060ed45abc213c19, 0x79ccfa8064f4fe9bd74cab931ed5c43b, 0x7882fd26b35b03d33ea2702139290221,
  0x771adfae6564482966c8eedb9a69d23f, 0x7594fc1cf900fe89dc9bcb413c8b53c7, 0x73f1b3e94ab67d8b5b5508f2a0ce6802,
  0x72316fe3386a10d59e8d0ac8091478a3, 0x7054a0196df53e76deeeced17d7d6cc2, 0x6e5bbbbd62103828b4798f1f5bc0674e,
  0x6c4741058a93188eeab0f7de060d4d29, 0x6a17b50dcf80b466f818e17b1e46c982, 0x67cda3b644be12e2dff3a86e9f984757,
  0x65699f8032c7f2f41025de079d335073, 0x62ec4169772401863e03e9474c0f1a40, 0x605628c645b573885d1bd1f75c8658ad,
  0x5da7fb1954847b9f60a8c1ce5cecc9da, 0x5ae263ea7bed748ad63c3667a58d24c6]
/-- sin (j/1024) * 2^127 -/
def sin1024 : List Nat := [
  0x00000000000000000000000000000000, 0x001fffffaaaaaaeeeeeed4ed4edab4c7, 0x003ffffd55555dddddd0dd0ddc6bff9c,
  0x005ffff7000040cccbeea0ebcaf8ad45, 0x007fffeaaaabbbbbb53b53cc593724c5, 0x009fffd6555896aa8baa294ec5dc247f,
  0x00bfffb8000819992a83abb3332105b8, 0x00dfff8daabc2c8741bb1396df88b351, 0x00ffff55557777743743a27309108086,
  0x011fff0d003d825efc6601cbcfcd0c7d, 0x013ffeb2ab12d545d515a9bc6ca75f8e, 0x015ffe4455fd18260f46526e10776f29,
  0x017ffdc0010332fba8417506bf093578, 0x019ffd23ac2d6dc0ddfbe1bd78a08a16, 0x01bffc6d5785906daa6b7201033be99a,
  0x01dffb9b031702f726dcdefea3135a80, 0x01fffaaaaeeeed4ed549c6560f889ee5, 0x021ff99a5b1c5761cdaee867eed8e43e,
  0x023ff86807b04917cd62ad6c1f44246b, 0x025ff711b4bdea52266c005d0fef6e9e, 0x027ff595625aa2ea8cd990c56667531f,
  0x029ff3f1109e3ab1c0198e9d2736b2ad, 0x02bff222bfa2f96e0e51f5a390623a3c, 0x02dff0286f85c6d9afb98002cb9dddef,
  0x02ffee0020664aa0f7f15a8a9399b39b, 0x031feba7d2670c605b5fb76edba69dbf, 0x033fe91d85ad93a2468b5f377b074d5b,
  0x035fe65f3a6287dcc578626dcd5b3b76, 0x037fe36af0b1d06ef906119527815be2, 0x039fe03ea8cab49e584e641aebe77316,
  0x03bfdcd862dffb93bc06fa2af24729ac, 0x03dfd9361f280c5831e3e8b4dd1f3301]
/-- cos (j/1024) * 2^127 -/
def cos1024 : List Nat := [
  0x80000000000000000000000000000000, 0x7ffffc0000055555527d27d34d34d328, 0x7ffff000005555549f49f56f56f4db64,
  0x7fffdc0001affff7e6667b3a8386e721, 0x7fffc00005555527d27df7df7ba8158b, 0x7fff9c000d0554a7b8e8664d1f4bd6b7,
  0x7fff70001afffdf999ae6db656203115, 0x7fff3c003205503a1f9171917a80fa18, 0x7fff0000555549f4a01a0196dada0c19,
  0x7ffebc0088afe8ef1baf69bd66cde7e8, 0x7ffe7000d05529ee3dbba2340acba3dd, 0x7ffe1c01310508715cdf5f55761495af,
  0x7ffdc001afff7e667b3a81930487d45f, 0x7ffd5c02530483d646cda5523edf945c, 0x7ffcf00320540e8819fa12b6d1628dec,
  0x7ffc7c041eae119dfc25cd50f2622e8c, 0x7ffc000555527d28a28a03a5ef356722, 0x7ffb7c06cc013db371329e85efb79f7a,
  0x7ffaf0088afa3bc87c36301eedabdd76, 0x7ffa5c0a9afd5b6c892e02b956bdb52e, 0x7ff9c00d054a7b9310f68706cd345731,
  0x7ff91c0fd3a1758a41c0e1e6f4c84baa, 0x7ff8701310421c5f017ed981266a6456, 0x7ff7bc16c5ec3c38f0b2e18c3f2a7dd4,
  0x7ff7001affdf99ae6dae86977bcf24ae, 0x7ff63c1fc9dbf1109849f8206c148055, 0x7ff570253020f5af561ff13a75f17427,
  0x7ff49c2b3f6e51155759bf841aae2df5, 0x7ff3c0320503a23c1c17a81d2d07dedb, 0x7ff2dc398ea07cb7fa826a476112ae4b,
  0x7ff1f041ea8467dc25931f500c05b541, 0x7ff0fc4b276eddd6b49f3756839da0ea]
/-- pi / 4 * 2^192 -/
def quarter : Nat := 0xc90fdaa22168c234c4c6628b80dc1cd129024e088a67cc74

/-- sin u 2^128 for u = U / 2^128 < 2^-10. -/
def sinSmall (U : Nat) : Nat :=
  let v := high U U
  U - high (high U v) (inverses.getD 1 0 - high (inverses.getD 3 0 - high (inverses.getD 5 0 - high (inverses.getD 7 0) v) v) v)

/-- sin and cos of i/32 + j/1024, 2^126 times. -/
def pairS (i j : Nat) : Nat := high (sin32.getD i 0) (cos1024.getD j 0) + high (cos32.getD i 0) (sin1024.getD j 0)
def pairC (i j : Nat) : Nat := high (cos32.getD i 0) (cos1024.getD j 0) - high (sin32.getD i 0) (sin1024.getD j 0)

/-- sin t 2^126 and cos t 2^126 for t = T / 2^128. -/
def trigPart (T : Nat) : Nat × Nat :=
  let u := T % 2 ^ 118
  let a := sinSmall u
  let b := 2 * high (sinSmall (u / 2)) (sinSmall (u / 2))
  let s := pairS (T / 2 ^ 123) (T / 2 ^ 118 % 32)
  let c := pairC (T / 2 ^ 123) (T / 2 ^ 118 % 32)
  (s - high s b + high c a, c - high c b - high s a)

/-- The number k of quarter turns next to V / 2^128, whether they are too many, and the rest. -/
def quarters (V : Nat) : Nat × Bool × Nat :=
  let k := (V / 2 ^ 88 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104
  let H := 2 * k * quarter / 2 ^ 64
  if H ≤ V then (k, false, V - H) else (k, true, H - V)

/-- After k quarter turns. -/
def turned (k : Nat) (s c : Int) : Int × Int :=
  if k % 4 = 0 then (s, c) else if k % 4 = 1 then (c, -s) else if k % 4 = 2 then (-s, -c) else (-c, s)

/-- Sine and cosine of the middle of the ball, if it is for this. -/
def quickTrig (x : Ball) (p : Int) : Option (Ball × Ball) :=
  if 4 ≤ p ∧ p ≤ 112 ∧ x.m ≠ 0 ∧ len x.m.natAbs ≤ 120 ∧ len x.r ≤ 32 ∧ -2 ^ 40 ≤ x.e ∧ x.e ≤ 2 ^ 40 ∧ len x.m.natAbs + x.e ≤ 20 ∧
      p - 118 ≤ len x.m.natAbs + x.e then
    let q := quarters (shift x.m.natAbs (x.e + 128))
    if q.2.2 < 26 * 2 ^ 123 then
      let t := trigPart q.2.2
      let r := turned q.1 (if q.2.1 then -(t.1 : Int) else t.1) t.2
      some ({ m := if x.m < 0 then -r.1 else r.1, r := 20, e := -126 }, { m := r.2, r := 20, e := -126 })
    else none
  else none

/-- `sin_cos`. -/
def sinCos (x : Ball) (p : Int) : Result (Ball × Ball) :=
  match quickTrig x p with
  | some z => if 0 < len x.r + x.e then .error .tooFew else do
    let s ← round z.1 (p + 8)
    let c ← round z.2 (p + 8)
    trigRest x (s, c) p
  | none => sinCosLong x p

def sin (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).1 (lit 0) p
def cos (x : Ball) (p : Int) : Result Ball := do add (← sinCos x p).2 (lit 0) p

/-! ### The tables -/

/-- Is the ball between a / 2^s and b / 2^s? -/
def inBand (c : Ball) (a b : Int) (s : Nat) : Bool :=
  decide (-300 ≤ c.e ∧ a * 2 ^ (300 - s) ≤ (c.m - c.r) * 2 ^ (c.e + 300).toNat ∧ (c.m + c.r) * 2 ^ (c.e + 300).toNat ≤ b * 2 ^ (300 - s) ∧ s ≤ 300)

/-- Are the two balls between these numbers? -/
def bothIn (r : Result (Ball × Ball)) (a1 b1 a2 b2 : Int) (s : Nat) : Bool := match r with
  | .ok c => inBand c.1 a1 b1 s && inBand c.2 a2 b2 s
  | .error _ => false

theorem trig32 : ∀ i : Nat, i < 26 → bothIn (sinCosLong { m := (i : Int), r := 0, e := -5 } 150)
    (sin32.getD i 0) (sin32.getD i 0 + 1) (cos32.getD i 0) (cos32.getD i 0 + 1) 127 = true := by decide +kernel
theorem trig1024 : ∀ j : Nat, j < 32 → bothIn (sinCosLong { m := (j : Int), r := 0, e := -10 } 150)
    (sin1024.getD j 0) (sin1024.getD j 0 + 1) (cos1024.getD j 0) (cos1024.getD j 0 + 1) 127 = true := by decide +kernel
/-- The sine of a quarter turn is 1 and its cosine 0, but for 2^-150. -/
theorem tableTurn : bothIn (sinCosLong { m := ((2 * quarter : Nat) : Int), r := 0, e := -192 } 180) (2 ^ 150 - 1) (2 ^ 150 + 1) (-1) 1 150 = true := by decide +kernel
/-- The tables put together: the cosine is no less than 1/2, and neither is above 1. -/
theorem pairs : ∀ i : Nat, i < 26 → ∀ j : Nat, j < 32 → high (sin32.getD i 0) (sin1024.getD j 0) ≤ high (cos32.getD i 0) (cos1024.getD j 0) ∧
    2 ^ 125 ≤ pairC i j ∧ pairC i j ≤ 2 ^ 126 ∧ pairS i j ≤ 2 ^ 126 := by decide +kernel

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {sn cs : K → K}

theorem inBand_sound {v : K} {c : Ball} (hv : Holds v c) {a b : Int} {s : Nat} (t : inBand c a b s = true) :
    (a : K) ≤ v * 2 ^ s ∧ v * 2 ^ s ≤ (b : K) := by
  unfold inBand at t
  have t := _root_.of_decide_eq_true t
  obtain ⟨t0, t1, t2, t3⟩ := t
  unfold Holds at hv
  obtain ⟨n, hn⟩ : ∃ n : Nat, c.e = n - (300 : Nat) := ⟨(c.e + 300).toNat, by omega⟩
  rw [show (c.e + 300).toNat = n by omega] at t1 t2
  have t1 := le_cast (K := K) t1
  have t2 := le_cast (K := K) t2
  rw [Ring.intCast_mul, Ring.intCast_mul, cast_pow, cast_pow] at t1 t2
  have pw : (2 : K) ^ c.e * 2 ^ (300 : Nat) = 2 ^ n := by
    rw [← Field.zpow_natCast, ← Field.zpow_add two_ne, hn, ← Field.zpow_natCast]; congr 1; omega
  have p300 := Std.le_of_lt (pow_pos (K := K) 300)
  have v1 := OrderedRing.mul_le_mul_of_nonneg_right hv.1 p300
  have v2 := OrderedRing.mul_le_mul_of_nonneg_right hv.2 p300
  rw [Semiring.mul_assoc, pw] at v1 v2
  have sp : (2 : K) ^ 300 = 2 ^ s * 2 ^ (300 - s) := by rw [← Semiring.pow_add]; congr 1; omega
  rw [sp, ← Semiring.mul_assoc] at v1 v2
  constructor <;> apply le_of_mul (pow_pos (K := K) (300 - s))
  · exact Std.le_trans t1 v1
  · exact Std.le_trans v2 t2

theorem both_sound (t : IsTrig sn cs) {m k p : Int} (hp : 0 < p) {a1 b1 a2 b2 : Int} {s : Nat}
    (r : bothIn (sinCosLong { m := m, r := 0, e := k } p) a1 b1 a2 b2 s = true) :
    ((a1 : K) ≤ sn ((m : K) * 2 ^ k) * 2 ^ s ∧ sn ((m : K) * 2 ^ k) * 2 ^ s ≤ (b1 : K)) ∧
    ((a2 : K) ≤ cs ((m : K) * 2 ^ k) * 2 ^ s ∧ cs ((m : K) * 2 ^ k) * 2 ^ s ≤ (b2 : K)) := by
  unfold bothIn at r
  split at r
  · next c hc =>
    have v := sinCosLong_sound t hp point hc
    rw [Bool.and_eq_true] at r
    exact ⟨inBand_sound v.1 r.1, inBand_sound v.2 r.2⟩
  · cases r

/-! ### Differences -/

theorem le_of_val {h : K} (u : Unit128 h) {N M : Nat} (l : val h N ≤ val h M) : N ≤ M := by
  apply Classical.byContradiction
  intro c
  have a := val_mono u (show M + 1 ≤ N by omega)
  have p := u.pos
  rw [val_add, val_one] at a
  grind
theorem val_sub (h : K) {N M : Nat} (l : M ≤ N) : val h (N - M) = val h N - val h M := by
  have := val_add h (N - M) M
  rw [show N - M + M = N by omega] at this
  grind

/-- One step c - a y of the series, from a. -/
theorem alt_step {h : K} (u : Unit128 h) {F A V : Nat} {c a y : K} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 1048576) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2)
    (hA : -(6 * h) ≤ val h A - a ∧ val h A - a ≤ 6 * h) (hF : -h ≤ val h F - c ∧ val h F - c ≤ 0) (hV : y - 3 * h ≤ val h V ∧ val h V ≤ y)
    (hc : 1 / 10000 ≤ c) :
    high A V ≤ F ∧ -(6 * h) ≤ val h (F - high A V) - (c - a * y) ∧ val h (F - high A V) - (c - a * y) ≤ 6 * h := by
  have n := high_near u A V
  have p := u.pos
  have s := u.small
  have A0 := val_nonneg u A
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left hV.2 A0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left hV.1 A0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right hA.2 y0
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right hA.1 y0
  have m5 := OrderedRing.mul_le_mul_of_nonneg_left y1 (Std.le_of_lt p)
  have m6 := OrderedRing.mul_le_mul_of_nonneg_left y1 a0
  have m7 := OrderedRing.mul_le_mul_of_nonneg_right (show val h A ≤ 1 / 2 + 6 * h by grind) (Std.le_of_lt p)
  have m8 := OrderedRing.mul_le_mul_of_nonneg_left s (Std.le_of_lt p)
  have l : high A V ≤ F := le_of_val u (by grind)
  refine ⟨l, ?_⟩
  rw [val_sub h l]
  constructor <;> grind

theorem alt_range {c a y : K} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 1048576) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (hc : 1 / 10000 ≤ c) :
    0 ≤ c - a * y ∧ c - a * y ≤ c := by
  have m := OrderedRing.mul_le_mul_of_nonneg_left y1 a0
  have n := OrderedRing.mul_nonneg a0 y0
  constructor <;> grind

/-! ### sin u -/

theorem sin_series (t : IsTrig sn cs) {h : K} (u : Unit128 h) {x : K} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 1024) :
    -h ≤ sn x - x * (1 - x * x * (1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (x * x)) * (x * x)) * (x * x))) ∧
    sn x - x * (1 - x * x * (1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (x * x)) * (x * x)) * (x * x))) ≤ h := by
  have o := u.one
  have hp := u.pos
  rcases (show x = 0 ∨ 0 < x by grind) with z | p
  · rw [z, sin_zero t]; constructor <;> grind
  have r1 : (((sinTerm (0 + 0 + 1) : Nat) : Int) : K) = 6 := Ring.intCast_ofNat 6
  have r2 : (((sinTerm (0 + 1 + 1) : Nat) : Int) : K) = 20 := Ring.intCast_ofNat 20
  have r3 : (((sinTerm (0 + 2 + 1) : Nat) : Int) : K) = 42 := Ring.intCast_ofNat 42
  have r4 : (((sinTerm (0 + 3 + 1) : Nat) : Int) : K) = 72 := Ring.intCast_ofNat 72
  have r5 : (((sinTerm (0 + 4 + 1) : Nat) : Int) : K) = 110 := Ring.intCast_ofNat 110
  have e1 : prod (sincRatio x) 0 5 = -(x ^ 10 / 39916800) := by simp only [prod, sincRatio]; rw [r1, r2, r3, r4, r5]; grind
  have e2 : 1 + sum (sincRatio x) 0 5 = 1 - x * x * (1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (x * x)) * (x * x)) * (x * x)) - x ^ 10 / 39916800 := by
    simp only [sum, prod, sincRatio]; rw [r1, r2, r3, r4, r5]; grind
  have q10 := pow_le x0 x1 10
  have p10 : 0 ≤ x ^ 10 := q10.1
  have n := sinc_near t p (by grind) (n := 5) (t := x ^ 10 / 39916800) (by rw [e1]; grind) (by rw [e1]; grind)
  rw [e2] at n
  have d : sn x / x * x = sn x := by rw [Field.div_mul_cancel]; grind
  have a := OrderedRing.mul_le_mul_of_nonneg_right n.1 x0
  have b := OrderedRing.mul_le_mul_of_nonneg_right n.2 x0
  have c := OrderedRing.mul_le_mul_of_nonneg_left x1 p10
  have b0 : x ^ 10 / 39916800 * x * 2 ≤ h := by grind
  have b1 : 0 ≤ x ^ 10 / 39916800 * x := by have := OrderedRing.mul_nonneg p10 x0; grind
  generalize x ^ 10 / 39916800 = w at *
  generalize x * x * (1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (x * x)) * (x * x)) * (x * x)) = g at *
  constructor <;> grind

theorem sinSmall_le (U : Nat) (l : inverses.getD 1 0 - high (inverses.getD 3 0 - high (inverses.getD 5 0 - high (inverses.getD 7 0) (high U U)) (high U U)) (high U U) ≤ 2 ^ 128)
    (m : U ≤ 2 ^ 128) : high (high U (high U U)) (inverses.getD 1 0 - high (inverses.getD 3 0 - high (inverses.getD 5 0 - high (inverses.getD 7 0) (high U U)) (high U U)) (high U U)) ≤ U := by
  have a := high_le (A := high U (high U U)) l
  have b := high_le (A := U) m
  have c := high_le (A := U) (show high U U ≤ 2 ^ 128 by omega)
  omega

theorem sinSmall_near (t : IsTrig sn cs) {h : K} (u : Unit128 h) {U : Nat} (hU : U ≤ 2 ^ 118) :
    sinSmall U ≤ U ∧ -(5 * h) ≤ val h (sinSmall U) - sn (val h U) ∧ val h (sinSmall U) - sn (val h U) ≤ 5 * h := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have x0 := val_nonneg u U
  have x1 := val_mono u hU
  have x1 : val h U ≤ 1 / 1024 := by unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have ser := sin_series t u x0 x1
  have inv : ∀ q : Nat, q < 10 → _ := fun q hq => inv_near u (tableInverses q hq).1 (tableInverses q hq).2
  have i1 := inv 1 (by decide)
  have i3 := inv 3 (by decide)
  have i5 := inv 5 (by decide)
  have i7 := inv 7 (by decide)
  rw [show ((fact (1 + 2) : Int) : K) = 6 from Ring.intCast_ofNat 6] at i1
  rw [show ((fact (3 + 2) : Int) : K) = 120 from Ring.intCast_ofNat 120] at i3
  rw [show ((fact (5 + 2) : Int) : K) = 5040 from Ring.intCast_ofNat 5040] at i5
  rw [show ((fact (7 + 2) : Int) : K) = 362880 from Ring.intCast_ofNat 362880] at i7
  have le := sinSmall_le U
  unfold sinSmall
  dsimp only
  have hv := high_near u U U
  have hw := high_near u U (high U U)
  generalize high U U = V at *
  generalize high U V = W at *
  have y0 : 0 ≤ val h U * val h U := OrderedRing.mul_nonneg x0 x0
  have y1 : val h U * val h U ≤ 1 / 1048576 := by have := OrderedRing.mul_le_mul_of_nonneg_left x1 x0; grind
  have ym := fun (c : K) (c0 : 0 ≤ c) => And.intro (OrderedRing.mul_nonneg c0 y0) (OrderedRing.mul_le_mul_of_nonneg_left y1 c0)
  have s5 := alt_step u (c := 1 / 5040) (a := 1 / 362880) y0 y1 (by grind) (by grind) (A := inverses.getD 7 0) (by constructor <;> grind) i5 hv (by grind)
  have b5 := ym (1 / 362880) (by grind)
  generalize inverses.getD 5 0 - high (inverses.getD 7 0) V = A5 at *
  have s3 := alt_step u (c := 1 / 120) (a := 1 / 5040 - 1 / 362880 * (val h U * val h U)) y0 y1 (by grind) (by grind) s5.2 i3 hv (by grind)
  have b3 := ym (1 / 5040 - 1 / 362880 * (val h U * val h U)) (by grind)
  generalize inverses.getD 3 0 - high A5 V = A3 at *
  have s1 := alt_step u (c := 1 / 6) (a := 1 / 120 - (1 / 5040 - 1 / 362880 * (val h U * val h U)) * (val h U * val h U)) y0 y1 (by grind) (by grind) s3.2 i1 hv (by grind)
  have b1 := ym (1 / 120 - (1 / 5040 - 1 / 362880 * (val h U * val h U)) * (val h U * val h U)) (by grind)
  have top : inverses.getD 1 0 - high A3 V ≤ 2 ^ 128 := Nat.le_trans (Nat.sub_le _ _) (by decide)
  have le := le top (by omega)
  generalize inverses.getD 1 0 - high A3 V = A1 at *
  have n := high_near u W A1
  refine ⟨Nat.sub_le _ _, ?_⟩
  rw [val_sub h le]
  have g0 : 0 ≤ 1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (val h U * val h U)) * (val h U * val h U)) * (val h U * val h U) ∧
      1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (val h U * val h U)) * (val h U * val h U)) * (val h U * val h U) ≤ 1 / 6 := by
    exact alt_range y0 y1 (alt_range y0 y1 (alt_range y0 y1 (by grind) (by grind) (by grind)).1 (by grind) (by grind)).1 (by grind) (by grind)
  generalize 1 / 6 - (1 / 120 - (1 / 5040 - 1 / 362880 * (val h U * val h U)) * (val h U * val h U)) * (val h U * val h U) = g at *
  clear i1 i3 i5 i7 s5 s3 b5 b3 b1 ym inv
  generalize sn (val h U) = r at *
  have W0 := val_nonneg u W
  have A0 := val_nonneg u A1
  generalize val h (high W A1) = z at *
  generalize val h W = w at *
  generalize val h A1 = a at *
  generalize val h V = v at *
  generalize val h U = x at *
  generalize hy : x * x = y at *
  -- w is near x y
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left hv.1 x0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left hv.2 x0
  have m3 := OrderedRing.mul_le_mul_of_nonneg_right x1 (Std.le_of_lt hp)
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right x1 y0
  have xy0 := OrderedRing.mul_nonneg x0 y0
  have w1 : -(4 * h) ≤ w - x * y ∧ w - x * y ≤ 0 := by constructor <;> grind
  have m5 := OrderedRing.mul_le_mul_of_nonneg_left s1.2.1 W0
  have m6 := OrderedRing.mul_le_mul_of_nonneg_left s1.2.2 W0
  have m7 := OrderedRing.mul_le_mul_of_nonneg_right w1.1 g0.1
  have m8 := OrderedRing.mul_le_mul_of_nonneg_right w1.2 g0.1
  have m9 := OrderedRing.mul_le_mul_of_nonneg_left g0.2 (Std.le_of_lt hp)
  have m10 := OrderedRing.mul_le_mul_of_nonneg_right (show w ≤ 1 / 1000000 by grind) (Std.le_of_lt hp)
  rw [show x * (1 - y * g) = x - x * y * g by grind] at ser
  constructor <;> grind

/-! ### sin t and cos t -/

theorem cos_half (t : IsTrig sn cs) (x : K) : cs x = 1 - 2 * (sn (x / 2) * sn (x / 2)) := by
  have a := t.addC (x / 2) (x / 2)
  have b := squares t (x / 2)
  rw [show x / 2 + x / 2 = x by grind] at a
  grind

theorem trig_unit (t : IsTrig sn cs) (x : K) : (-1 ≤ sn x ∧ sn x ≤ 1) ∧ (-1 ≤ cs x ∧ cs x ≤ 1) := by
  have a := squares t x
  have b := square_nonneg (sn x)
  have c := square_nonneg (cs x)
  exact ⟨unit_bound (by grind), unit_bound (by grind)⟩

/-- 1 - cos u -/
theorem versine_near (t : IsTrig sn cs) {h : K} (u : Unit128 h) {U : Nat} (hU : U ≤ 2 ^ 118) :
    -(7 * h) ≤ val h (2 * high (sinSmall (U / 2)) (sinSmall (U / 2))) - (1 - cs (val h U)) ∧
    val h (2 * high (sinSmall (U / 2)) (sinSmall (U / 2))) - (1 - cs (val h U)) ≤ 7 * h := by
  have hp := u.pos
  have hs := u.small
  obtain ⟨-, a⟩ := sinSmall_near t u (U := U / 2) (by omega)
  generalize sinSmall (U / 2) = S at *
  have n := high_near u S S
  rw [Nat.mul_comm, val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2, cos_half t]
  have x0 := val_nonneg u U
  have x1 := val_mono u hU
  have x1 : val h U ≤ 1 / 1024 := by have o := u.one; unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have c1 := val_mono u (show U / 2 * 2 ≤ U by omega)
  have c2 := val_mono u (show U ≤ U / 2 * 2 + 1 by omega)
  rw [val_add, val_one, val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c2
  rw [val_mul, show ((2 : Nat) : Int) = 2 by rfl, show ((2 : Int) : K) = 2 from Ring.intCast_ofNat 2] at c1
  have d := (near_angle t (x := val h (U / 2)) (y := val h U / 2) (t := h) (by grind) (by grind) (by grind)).1
  have r := sin_small t (y := val h U / 2) (by grind) (by grind)
  generalize sn (val h (U / 2)) = q at *
  generalize sn (val h U / 2) = s at *
  have S0 := val_nonneg u S
  generalize val h (high S S) = z at *
  generalize val h S = g at *
  have e1 : -(6 * h) ≤ g - s := by grind
  have e2 : g - s ≤ 6 * h := by grind
  have b := mul_bound (a := g - s) (b := g + s) (A := 6 * h) (B := 1 / 512) e1 e2 (by grind) (by grind)
  have e : (g - s) * (g + s) = g * g - s * s := by grind
  rw [e] at b
  constructor <;> grind

/-- A number n of the tables, for y. -/
theorem half_val {h : K} (u : Unit128 h) {n : Nat} {y : K} (a : (((n : Int)) : K) ≤ y * 2 ^ 127) (b : y * 2 ^ 127 ≤ ((((n : Int) + 1 : Int)) : K)) :
    -h ≤ val h n - y / 2 ∧ val h n - y / 2 ≤ 0 := by
  have o := u.one
  have p := Std.le_of_lt u.pos
  have hh : (2 : K) ^ 127 * h = 1 / 2 := by grind
  have a := OrderedRing.mul_le_mul_of_nonneg_right a p
  have b := OrderedRing.mul_le_mul_of_nonneg_right b p
  rw [Semiring.mul_assoc, hh] at a b
  rw [Ring.intCast_add, Ring.intCast_one] at b
  unfold val; constructor <;> grind

/-- The product of two numbers of the tables. -/
theorem pair_near {h : K} (u : Unit128 h) {A B : Nat} {x y : K} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (a : -h ≤ val h A - x / 2 ∧ val h A - x / 2 ≤ 0)
    (b : -h ≤ val h B - y / 2 ∧ val h B - y / 2 ≤ 0) : -(4 * h) ≤ val h (high A B) - x * y / 4 ∧ val h (high A B) - x * y / 4 ≤ 0 := by
  have n := high_near u A B
  have p := u.pos
  have A0 := val_nonneg u A
  have B0 := val_nonneg u B
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left (show val h B ≤ y / 2 by grind) A0
  have m2 := OrderedRing.mul_le_mul_of_nonneg_right (show val h A ≤ x / 2 by grind) (show 0 ≤ y / 2 by grind)
  have m3 := OrderedRing.mul_le_mul_of_nonneg_left (show y / 2 - h ≤ val h B by grind) A0
  have m4 := OrderedRing.mul_le_mul_of_nonneg_right (show x / 2 - h ≤ val h A by grind) (show 0 ≤ y / 2 by grind)
  have m5 := OrderedRing.mul_le_mul_of_nonneg_right (show val h A ≤ 1 / 2 by grind) (Std.le_of_lt p)
  have m6 := OrderedRing.mul_le_mul_of_nonneg_right hy.2 (Std.le_of_lt p)
  constructor <;> grind

theorem tables_near (t : IsTrig sn cs) {h : K} (u : Unit128 h) {i j : Nat} (hi : i < 26) (hj : j < 32) :
    (-(8 * h) ≤ val h (pairS i j) - sn (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ∧
      val h (pairS i j) - sn (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ≤ 0) ∧
    (-(4 * h) ≤ val h (pairC i j) - cs (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ∧
      val h (pairC i j) - cs (((i : Int) : K) * 2 ^ (-5 : Int) + ((j : Int) : K) * 2 ^ (-10 : Int)) / 4 ≤ 4 * h) := by
  have a := both_sound t (by omega) (trig32 i hi)
  have b := both_sound t (by omega) (trig1024 j hj)
  have r := (pairs i hi j hj).1
  rw [t.addS, t.addC]
  have ua := trig_unit t (((i : Int) : K) * 2 ^ (-5 : Int))
  have ub := trig_unit t (((j : Int) : K) * 2 ^ (-10 : Int))
  have pos : ∀ {n : Nat} {y : K}, ((n : Int) : K) ≤ y * 2 ^ 127 → 0 ≤ y := by
    intro n y l
    have p := pow_pos (K := K) 127
    have z := le_cast (K := K) (show (0 : Int) ≤ n by omega)
    rw [Ring.intCast_zero] at z
    exact le_of_mul p (by grind)
  have a1 := pos a.1.1; have a2 := pos a.2.1; have b1 := pos b.1.1; have b2 := pos b.2.1
  have sa := half_val u a.1.1 a.1.2
  have ca := half_val u a.2.1 a.2.2
  have sb := half_val u b.1.1 b.1.2
  have cb := half_val u b.2.1 b.2.2
  have p1 := pair_near u ⟨a1, ua.1.2⟩ ⟨b2, ub.2.2⟩ sa cb
  have p2 := pair_near u ⟨a2, ua.2.2⟩ ⟨b1, ub.1.2⟩ ca sb
  have p3 := pair_near u ⟨a2, ua.2.2⟩ ⟨b2, ub.2.2⟩ ca cb
  have p4 := pair_near u ⟨a1, ua.1.2⟩ ⟨b1, ub.1.2⟩ sa sb
  unfold pairS pairC
  rw [val_add, val_sub h r]
  clear a b a1 a2 b1 b2 sa ca sb cb ua ub pos r
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- What is taken away is not more than what is there. -/
theorem trig_differences {T : Nat} (ht : T < 26 * 2 ^ 123) :
    let u := T % 2 ^ 118
    let a := sinSmall u
    let b := 2 * high (sinSmall (u / 2)) (sinSmall (u / 2))
    let s := pairS (T / 2 ^ 123) (T / 2 ^ 118 % 32)
    let c := pairC (T / 2 ^ 123) (T / 2 ^ 118 % 32)
    a ≤ 2 ^ 118 ∧ b ≤ 2 ^ 107 ∧ high s b ≤ s ∧ high c b ≤ 2 ^ 105 ∧ high s a ≤ 2 ^ 116 ∧ high c a ≤ 2 ^ 116 ∧ 2 ^ 125 ≤ c ∧ c ≤ 2 ^ 126 ∧ s ≤ 2 ^ 126 := by
  dsimp only
  obtain ⟨-, c1, c2, s2⟩ := pairs (T / 2 ^ 123) (by omega) (T / 2 ^ 118 % 32) (by omega)
  have a1 : sinSmall (T % 2 ^ 118) ≤ 2 ^ 118 := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have a2 : sinSmall (T % 2 ^ 118 / 2) ≤ 2 ^ 117 := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have b1 := high_le (A := sinSmall (T % 2 ^ 118 / 2)) a2
  generalize pairS (T / 2 ^ 123) (T / 2 ^ 118 % 32) = s at *
  generalize pairC (T / 2 ^ 123) (T / 2 ^ 118 % 32) = c at *
  generalize sinSmall (T % 2 ^ 118) = a at *
  generalize sinSmall (T % 2 ^ 118 / 2) = g at *
  have b2 : 2 * high g g ≤ 2 ^ 107 := by omega
  generalize 2 * high g g = b at *
  have h1 := high_le (A := s) b2
  have h2 := high_le (A := c) b2
  have h3 := high_le (A := s) a1
  have h4 := high_le (A := c) a1
  refine ⟨a1, b2, ?_, ?_, ?_, ?_, c1, c2, s2⟩ <;> omega

theorem trigPart_near (t : IsTrig sn cs) {h : K} (u : Unit128 h) {T : Nat} (ht : T < 26 * 2 ^ 123) :
    (-(18 * h) ≤ val h (trigPart T).1 - sn (val h T) / 4 ∧ val h (trigPart T).1 - sn (val h T) / 4 ≤ 18 * h) ∧
    (-(18 * h) ≤ val h (trigPart T).2 - cs (val h T) / 4 ∧ val h (trigPart T).2 - cs (val h T) / 4 ≤ 18 * h) := by
  have o := u.one
  have hp := u.pos
  have hs := u.small
  have ts : T = T / 2 ^ 123 * 2 ^ 123 + T / 2 ^ 118 % 32 * 2 ^ 118 + T % 2 ^ 118 := by omega
  have df := trig_differences ht
  have tb := tables_near t u (show T / 2 ^ 123 < 26 by omega) (show T / 2 ^ 118 % 32 < 32 by omega)
  have u1 : T % 2 ^ 118 ≤ 2 ^ 118 := by omega
  have a := (sinSmall_near t u u1).2
  have b := versine_near t u u1
  have vt : val h T = (((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) + val h (T % 2 ^ 118) := by
    have c5 : (2 : K) ^ (-5 : Int) = 2 ^ 123 * h := by rw [show (-5 : Int) = -(5 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    have c10 : (2 : K) ^ (-10 : Int) = 2 ^ 118 * h := by rw [show (-10 : Int) = -(10 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c5, c10]
    conv => lhs; rw [ts]
    rw [val_add, val_add, val_mul, val_mul, cast_nat_pow, cast_nat_pow]
    unfold val; grind
  rw [vt, t.addS _ (val h (T % 2 ^ 118)), t.addC _ (val h (T % 2 ^ 118))]
  have x0 := val_nonneg u (T % 2 ^ 118)
  have x1 := val_mono u u1
  have x1 : val h (T % 2 ^ 118) ≤ 1 / 1024 := by unfold val at x1 ⊢; rw [cast_nat_pow] at x1; grind
  have us := trig_unit t (((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int))
  have sx := sin_small t x0 (by grind)
  have sh := sin_small t (y := val h (T % 2 ^ 118) / 2) (by grind) (by grind)
  have cx := cos_half t (val h (T % 2 ^ 118))
  have sq := mul_bound (a := sn (val h (T % 2 ^ 118) / 2)) (b := sn (val h (T % 2 ^ 118) / 2)) (A := 1 / 2048) (B := 1 / 2048) (by grind) (by grind) (by grind) (by grind)
  have sq0 := square_nonneg (sn (val h (T % 2 ^ 118) / 2))
  unfold trigPart
  dsimp only at df ⊢
  obtain ⟨-, -, d1, d2, d3, -, d4, d5, d6⟩ := df
  generalize sinSmall (T % 2 ^ 118) = A at *
  generalize 2 * high (sinSmall (T % 2 ^ 118 / 2)) (sinSmall (T % 2 ^ 118 / 2)) = B at *
  generalize pairS (T / 2 ^ 123) (T / 2 ^ 118 % 32) = S at *
  generalize pairC (T / 2 ^ 123) (T / 2 ^ 118 % 32) = C at *
  have n1 := high_near u S B
  have n2 := high_near u C A
  have n3 := high_near u C B
  have n4 := high_near u S A
  rw [val_add, val_sub h d1, val_sub h (show high S A ≤ C - high C B by omega), val_sub h (show high C B ≤ C by omega)]
  generalize sn (((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = s at *
  generalize cs (((T / 2 ^ 123 : Nat) : Int) * (2 : K) ^ (-5 : Int) + ((T / 2 ^ 118 % 32 : Nat) : Int) * (2 : K) ^ (-10 : Int)) = c at *
  generalize sn (val h (T % 2 ^ 118) / 2) * sn (val h (T % 2 ^ 118) / 2) = g at *
  generalize sn (val h (T % 2 ^ 118)) = p at *
  generalize cs (val h (T % 2 ^ 118)) = q at *
  generalize val h (high S B) = z1 at *
  generalize val h (high C A) = z2 at *
  generalize val h (high C B) = z3 at *
  generalize val h (high S A) = z4 at *
  generalize val h (T % 2 ^ 118) = x at *
  generalize val h S = S at *
  generalize val h C = C at *
  generalize val h A = A at *
  generalize val h B = B at *
  clear vt ts d1 d2 d3 d4 d5 d6 u1 ht
  -- each product near its own
  have near : ∀ {X Y x y e f : K}, -e ≤ X - x / 4 → X - x / 4 ≤ e → -f ≤ Y - y → Y - y ≤ f → -1 ≤ x → x ≤ 1 → -(1 / 512) ≤ Y → Y ≤ 1 / 512 →
      -(e / 512 + f / 4) ≤ X * Y - x * y / 4 ∧ X * Y - x * y / 4 ≤ e / 512 + f / 4 := by
    intro X Y x y e f a1 a2 b1 b2 c1 c2 d1 d2
    have m1 := mul_bound a1 a2 d1 d2
    have m2 := mul_bound (a := x) (b := Y - y) (A := 1) (B := f) c1 c2 b1 b2
    constructor <;> grind
  have B1 : -(1 / 512) ≤ B ∧ B ≤ 1 / 512 := by constructor <;> grind
  have A1 : -(1 / 512) ≤ A ∧ A ≤ 1 / 512 := by constructor <;> grind
  have q1 := near (X := S) (Y := B) (x := s) (y := 1 - q) (e := 8 * h) (f := 7 * h) tb.1.1 (by grind) b.1 b.2 us.1.1 us.1.2 B1.1 B1.2
  have q2 := near (X := C) (Y := A) (x := c) (y := p) (e := 4 * h) (f := 5 * h) tb.2.1 tb.2.2 a.1 a.2 us.2.1 us.2.2 A1.1 A1.2
  have q3 := near (X := C) (Y := B) (x := c) (y := 1 - q) (e := 4 * h) (f := 7 * h) tb.2.1 tb.2.2 b.1 b.2 us.2.1 us.2.2 B1.1 B1.2
  have q4 := near (X := S) (Y := A) (x := s) (y := p) (e := 8 * h) (f := 5 * h) tb.1.1 (by grind) a.1 a.2 us.1.1 us.1.2 A1.1 A1.2
  clear sx sh cx sq sq0 a b us x0 x1 near A1 B1 o hs
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := tb
  rw [show s * (1 - q) / 4 = s / 4 - s * q / 4 by grind] at q1
  rw [show c * (1 - q) / 4 = c / 4 - c * q / 4 by grind] at q3
  rw [show (s * q + c * p) / 4 = s * q / 4 + c * p / 4 by grind, show (c * q - s * p) / 4 = c * q / 4 - s * p / 4 by grind]
  generalize S * B = m1 at *
  generalize C * A = m2 at *
  generalize C * B = m3 at *
  generalize S * A = m4 at *
  generalize s * q / 4 = f1 at *
  generalize c * p / 4 = f2 at *
  generalize c * q / 4 = f3 at *
  generalize s * p / 4 = f4 at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ### Quarter turns -/

/-- pi/2, as in the table -/
def tableP : K := (((2 * quarter : Nat) : Int) : K) * 2 ^ (-192 : Int)

/-- Sine and cosine of n quarter turns. -/
def spin : Nat → K × K
  | 0 => (0, 1)
  | n + 1 => ((spin n).2, -(spin n).1)

theorem spin_is (n : Nat) : (spin n : K × K) = if n % 4 = 0 then (0, 1) else if n % 4 = 1 then (1, 0) else if n % 4 = 2 then (0, -1) else (-1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spin
    rw [ih]
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with c | c | c | c
    · rw [show (n + 1) % 4 = 1 by omega, c]; simp only [ite_true]; ext <;> simp <;> grind
    · rw [show (n + 1) % 4 = 2 by omega, c]; simp only [ite_true]; ext <;> simp
    · rw [show (n + 1) % 4 = 3 by omega, c]; simp only [ite_true]; ext <;> simp <;> grind
    · rw [show (n + 1) % 4 = 0 by omega, c]; simp only [ite_true]; ext <;> simp <;> grind

theorem turns (t : IsTrig sn cs) {h : K} (u : Unit128 h) (n : Nat) :
    (-(((n : Int) : K) * (h / 2097152)) ≤ sn (((n : Int) : K) * tableP) - (spin n).1 ∧ sn (((n : Int) : K) * tableP) - (spin n).1 ≤ ((n : Int) : K) * (h / 2097152)) ∧
    (-(((n : Int) : K) * (h / 2097152)) ≤ cs (((n : Int) : K) * tableP) - (spin n).2 ∧ cs (((n : Int) : K) * tableP) - (spin n).2 ≤ ((n : Int) : K) * (h / 2097152)) := by
  have b := both_sound t (by omega) tableTurn
  rw [show ((((2 * quarter : Nat) : Int)) : K) * 2 ^ (-192 : Int) = tableP from rfl] at b
  have o := u.one
  have hp := u.pos
  have e : (2 : K) ^ 150 * (h / 4194304) = 1 := by grind
  have p := pow_pos (K := K) 150
  rw [show ((2 ^ 150 - 1 : Int)) = 2 ^ 150 - 1 by rfl, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_neg, Ring.intCast_one, cast_pow] at b
  have s1 : -(h / 4194304) ≤ sn tableP - 1 := le_of_mul p (by grind)
  have s2 : sn tableP - 1 ≤ h / 4194304 := le_of_mul p (by grind)
  have c1 : -(h / 4194304) ≤ cs tableP := le_of_mul p (by grind)
  have c2 : cs tableP ≤ h / 4194304 := le_of_mul p (by grind)
  clear b e p o
  induction n with
  | zero =>
    rw [show (((0 : Nat) : Int) : K) = 0 from Ring.intCast_zero, show (0 : K) * tableP = 0 by grind, sin_zero t, t.one]
    unfold spin; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  | succ n ih =>
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by rfl, Ring.intCast_add, Ring.intCast_one,
      show (((n : Int) : K) + 1) * tableP = ((n : Int) : K) * tableP + tableP by grind, t.addS, t.addC,
      show (((n : Int) : K) + 1) * (h / 2097152) = ((n : Int) : K) * (h / 2097152) + 2 * (h / 4194304) by grind]
    have un := trig_unit t (((n : Int) : K) * tableP)
    unfold spin
    dsimp only
    generalize ((n : Int) : K) * (h / 2097152) = w at *
    generalize h / 4194304 = d at *
    generalize sn (((n : Int) : K) * tableP) = x at *
    generalize cs (((n : Int) : K) * tableP) = y at *
    have m1 := mul_bound un.1.1 un.1.2 c1 c2
    have m2 := mul_bound un.2.1 un.2.2 s1 s2
    have m3 := mul_bound un.2.1 un.2.2 c1 c2
    have m4 := mul_bound un.1.1 un.1.2 s1 s2
    rw [show y * (sn tableP - 1) = y * sn tableP - y by grind] at m2
    rw [show x * (sn tableP - 1) = x * sn tableP - x by grind] at m4
    clear un s1 s2 c1 c2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- k quarter turns and y. -/
theorem turned_near (t : IsTrig sn cs) {h : K} (u : Unit128 h) {k : Nat} (l : k ≤ 2 ^ 20) (y : K) :
    let r : K × K := if k % 4 = 0 then (sn y, cs y) else if k % 4 = 1 then (cs y, -sn y) else if k % 4 = 2 then (-sn y, -cs y) else (-cs y, sn y)
    (-h ≤ sn (((k : Int) : K) * tableP + y) - r.1 ∧ sn (((k : Int) : K) * tableP + y) - r.1 ≤ h) ∧
    (-h ≤ cs (((k : Int) : K) * tableP + y) - r.2 ∧ cs (((k : Int) : K) * tableP + y) - r.2 ≤ h) := by
  have a := turns t u k
  have hp := u.pos
  have nl := le_cast (K := K) (show (k : Int) ≤ 1048576 by omega)
  rw [show ((1048576 : Int) : K) = 1048576 from Ring.intCast_ofNat 1048576] at nl
  have w1 := OrderedRing.mul_le_mul_of_nonneg_right nl (show 0 ≤ h / 2097152 by grind)
  have w2 : ((k : Int) : K) * (h / 2097152) ≤ h / 2 := by grind
  have uy := trig_unit t y
  rw [spin_is] at a
  dsimp only
  rw [t.addS, t.addC]
  generalize ((k : Int) : K) * (h / 2097152) = w at *
  generalize sn (((k : Int) : K) * tableP) = S at *
  generalize cs (((k : Int) : K) * tableP) = C at *
  generalize sn y = p at *
  generalize cs y = q at *
  have go : ∀ {s c : K}, -w ≤ S - s → S - s ≤ w → -w ≤ C - c → C - c ≤ w →
      (-h ≤ S * q + C * p - (s * q + c * p) ∧ S * q + C * p - (s * q + c * p) ≤ h) ∧ (-h ≤ C * q - S * p - (c * q - s * p) ∧ C * q - S * p - (c * q - s * p) ≤ h) := by
    intro s c a1 a2 a3 a4
    have m1 := mul_bound a1 a2 uy.2.1 uy.2.2
    have m2 := mul_bound a3 a4 uy.1.1 uy.1.2
    have m3 := mul_bound a3 a4 uy.2.1 uy.2.2
    have m4 := mul_bound a1 a2 uy.1.1 uy.1.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with c | c | c | c <;>
    simp only [c, ite_true, show ¬ (1 : Nat) = 0 by decide, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, show ¬ (3 : Nat) = 0 by decide,
      show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide, ite_false] at a ⊢ <;>
    have g := go a.1.1 a.1.2 a.2.1 a.2.2 <;> clear go a uy <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem quarters_near {h : K} (u : Unit128 h) {V : Nat} (lv : V < 2 ^ 148) {k T : Nat} {b : Bool} (r : quarters V = (k, b, T)) :
    k ≤ 2 ^ 20 ∧ -h ≤ val h V - (((k : Int) : K) * tableP + if b then -val h T else val h T) ∧
    val h V - (((k : Int) : K) * tableP + if b then -val h T else val h T) ≤ 0 := by
  unfold quarters at r
  dsimp only at r
  have kl : (V / 2 ^ 88 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 ≤ 2 ^ 20 := by omega
  generalize (V / 2 ^ 88 * 0xa2f9836e4e441529 + 2 ^ 103) / 2 ^ 104 = n at *
  have o := u.one
  have p := pow_pos (K := K) 64
  have tl : ((n : Int) : K) * tableP * 2 ^ 64 = val h (2 * n * quarter) := by
    have c : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-192 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(128 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(128 : Nat) : Int) * 2 ^ 128 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableP val
    rw [show 2 * n * quarter = n * (2 * quarter) by rw [Nat.mul_comm 2 n, Nat.mul_assoc], Int.natCast_mul n, Ring.intCast_mul, ← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (2 * n * quarter) (2 ^ 64))
  have b := val_mono u (show 2 * n * quarter ≤ (2 * n * quarter / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  generalize 2 * n * quarter / 2 ^ 64 = H at *
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  split at r
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h g]; simp only [Bool.false_eq_true, ite_false]; constructor <;> grind
  · next g =>
    cases r
    refine ⟨kl, ?_⟩
    rw [val_sub h (show V ≤ H by omega)]; simp only [ite_true]; constructor <;> grind

/-! ### sin x and cos x -/

/-- From the numbers S and C near sin t / 4 and cos t / 4 to those for the whole angle, X and Y. -/
theorem turned_ball {h γ σ X Y v3 v4 : K} (hp : 0 < h) {k : Nat} {I J : Int}
    (pn : -(18 * h) ≤ (J : K) * h - γ / 4 ∧ (J : K) * h - γ / 4 ≤ 18 * h) (q5 : -(72 * h) ≤ 4 * ((I : K) * h) - σ ∧ 4 * ((I : K) * h) - σ ≤ 72 * h)
    (tn : let r : K × K := if k % 4 = 0 then (σ, γ) else if k % 4 = 1 then (γ, -σ) else if k % 4 = 2 then (-σ, -γ) else (-γ, σ)
      (-h ≤ v3 - r.1 ∧ v3 - r.1 ≤ h) ∧ (-h ≤ v4 - r.2 ∧ v4 - r.2 ≤ h))
    (na : (-h ≤ X - v3 ∧ X - v3 ≤ h) ∧ (-h ≤ Y - v4 ∧ Y - v4 ≤ h)) :
    (-(80 * h) ≤ 4 * (((turned k I J).1 : K) * h) - X ∧ 4 * (((turned k I J).1 : K) * h) - X ≤ 80 * h) ∧
    (-(80 * h) ≤ 4 * (((turned k I J).2 : K) * h) - Y ∧ 4 * (((turned k I J).2 : K) * h) - Y ≤ 80 * h) := by
  have neg : ∀ n : Int, ((-n : Int) : K) * h = -((n : K) * h) := fun n => by rw [Ring.intCast_neg]; grind
  unfold turned
  dsimp only at tn
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with c | c | c | c <;>
    simp only [c, ite_true, show ¬ (1 : Nat) = 0 by decide, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, show ¬ (3 : Nat) = 0 by decide,
      show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide, ite_false, neg] at tn ⊢ <;>
    generalize (I : K) * h = i at * <;> generalize (J : K) * h = j at * <;> clear neg c <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem trig_near (t : IsTrig sn cs) {x : Ball} {p : Int} {z : Ball × Ball} (r : quickTrig x p = some z) :
    Holds (sn ((x.m : K) * 2 ^ x.e)) z.1 ∧ Holds (cs ((x.m : K) * 2 ^ x.e)) z.2 := by
  unfold quickTrig at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, m0, lm, -, -, -, lx, -⟩ := g
  have u := unit128 (K := K)
  generalize (2 : K) ^ (-(128 : Nat) : Int) = h at u
  have o := u.one
  have hp := u.pos
  have hs := u.small
  dsimp only at r
  split at r
  case isFalse => cases r
  next ht =>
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
  have sq := shift_near (K := K) x.m.natAbs (x.e + 128)
  generalize shift x.m.natAbs (x.e + 128) = V at *
  rcases hq : quarters V with ⟨k, b, T⟩
  rw [hq] at r ht
  dsimp only at r ht
  obtain ⟨kl, d1, d2⟩ := quarters_near u lv hq
  have pn := trigPart_near t u ht
  generalize trigPart T = P at *
  cases r
  -- the middle without its sign
  have ax : ((x.m.natAbs : Int) : K) * 2 ^ (x.e + 128) * h = ((x.m.natAbs : Int) : K) * 2 ^ x.e := by
    rw [Field.zpow_add two_ne, show ((2 : K) ^ (128 : Int)) = 2 ^ (128 : Nat) from Field.zpow_natCast 2 128]; grind
  have s1 := OrderedRing.mul_le_mul_of_nonneg_right sq.1 (Std.le_of_lt hp)
  have s2 := OrderedRing.mul_le_mul_of_nonneg_right sq.2 (Std.le_of_lt hp)
  rw [ax] at s1 s2
  rw [show ((V : Int) : K) * h = val h V from rfl] at s1
  rw [show (((V : Int) : K) + 1) * h = val h V + h by unfold val; grind] at s2
  have tn := turned_near t u kl (if b then -val h T else val h T)
  have na := near_angle t (x := ((k : Int) : K) * tableP + if b then -val h T else val h T) (y := ((x.m.natAbs : Int) : K) * 2 ^ x.e) (t := h)
    (by grind) (by grind) (by grind)
  clear d1 d2 s1 s2 ax sq hq
  have w : ∀ n : Int, (n : K) * 2 ^ (-126 : Int) = 4 * ((n : K) * h) := by
    intro n
    have c : (2 : K) ^ (-126 : Int) = 4 * h := by rw [show (-126 : Int) = -(126 : Nat) by rfl, Field.zpow_neg_natCast]; grind
    rw [c]; grind
  -- what the balls say
  have ball : ∀ (m : Int) (v : K), -(80 * h) ≤ 4 * ((m : K) * h) - v → 4 * ((m : K) * h) - v ≤ 80 * h → Holds v { m := m, r := 20, e := -126 } := by
    intro m v a b
    unfold Holds
    dsimp only
    rw [w, w, Ring.intCast_sub, Ring.intCast_add, show (((20 : Nat) : Int) : K) = 20 from Ring.intCast_ofNat 20]
    constructor <;> grind
  have both : let r := turned k (if b then -(P.1 : Int) else P.1) P.2
      (-(80 * h) ≤ 4 * ((r.1 : K) * h) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.1 : K) * h) - sn (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 80 * h) ∧
      (-(80 * h) ≤ 4 * ((r.2 : K) * h) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ∧ 4 * ((r.2 : K) * h) - cs (((x.m.natAbs : Int) : K) * 2 ^ x.e) ≤ 80 * h) := by
    have q1 : (((if b then -(P.1 : Int) else (P.1 : Int)) : Int) : K) * h = if b then -val h P.1 else val h P.1 := by
      split
      · rw [Ring.intCast_neg]; unfold val; grind
      · rfl
    have q2 : ((P.2 : Int) : K) * h = val h P.2 := rfl
    have q3 : sn (if b then -val h T else val h T) = if b then -sn (val h T) else sn (val h T) := by split <;> first | exact t.odd _ | rfl
    have q4 : cs (if b then -val h T else val h T) = cs (val h T) := by split <;> first | exact t.even _ | rfl
    have q5 : -(72 * h) ≤ 4 * (if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ∧
        4 * (if b then -val h P.1 else val h P.1) - (if b then -sn (val h T) else sn (val h T)) ≤ 72 * h := by
      split <;> constructor <;> grind
    rw [q3, q4] at tn
    rw [← q1] at q5
    rw [← q2] at pn
    exact turned_ball hp pn.2 q5 tn na
  dsimp only at both
  generalize turned k (if b then -(P.1 : Int) else P.1) P.2 = r at *
  dsimp only
  by_cases n : x.m < 0
  · simp only [n, ite_true]
    rw [show (x.m.natAbs : Int) = -x.m by omega, Ring.intCast_neg, show -(x.m : K) * 2 ^ x.e = -((x.m : K) * 2 ^ x.e) by grind, t.odd, t.even] at both
    refine ⟨ball _ _ ?_ ?_, ball _ _ both.2.1 both.2.2⟩ <;> rw [Ring.intCast_neg] <;> grind
  · simp only [n, ite_false]
    rw [show (x.m.natAbs : Int) = x.m by omega] at both
    exact ⟨ball _ _ both.1.1 both.1.2, ball _ _ both.2.1 both.2.2⟩

theorem sinCos_sound (t : IsTrig sn cs) {x : K} {a : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) {c : Ball × Ball}
    (r : sinCos a p = .ok c) : Holds (sn x) c.1 ∧ Holds (cs x) c.2 := by
  unfold sinCos at r
  split at r
  · next z hz =>
    split at r
    · cases r
    next r1 =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    obtain ⟨d, hd, r⟩ := bind_ok r
    have n := trig_near t hz
    exact trigRest_sound t r1 hx ⟨round_sound n.1 hy, round_sound n.2 hd⟩ r
  · exact sinCosLong_sound t hp hx r

theorem sin_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : sin a p = .ok c) : Holds (sn x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).1 (lit_sound 0) r
  rwa [Ring.intCast_zero, show sn x + 0 = sn x by grind] at this

theorem cos_sound (t : IsTrig sn cs) {x : K} {a c : Ball} {p : Int} (hp : 0 < p) (hx : Holds x a) (r : cos a p = .ok c) : Holds (cs x) c := by
  obtain ⟨z, hz, r⟩ := bind_ok r
  have := add_sound (sinCos_sound t hp hx hz).2 (lit_sound 0) r
  rwa [Ring.intCast_zero, show cs x + 0 = cs x by grind] at this

end

/-! ### 128 bits are enough -/

/-- The numbers of `trigPart` t, for t < 26/32. That no difference is negative is `trig_differences`; those of the series are in `alt_step`. -/
theorem trig_fits {T : Nat} (ht : T < 26 * 2 ^ 123) : (trigPart T).1 < 2 ^ 128 ∧ (trigPart T).2 < 2 ^ 128 := by
  have d := trig_differences ht
  unfold trigPart
  dsimp only at d ⊢
  omega

end Edoxa.Ball
