/-
`log` of `precise` for up to 244 bits (edoxac/runtime/quick256.h), and `log` for all.

The steps are those of QuickLog.lean with 256 bits behind the point. The t for the last step comes from two others: the guess with 64 bits, and one step
with 128. Nothing is assumed of it, for that d is small is tested. The error is below 240 units of 2^-256.

* `guess_free256`  whatever t is, the number computed from it is near log x, if d is below 2^-110
* `log_near256`    log x for the middle of a ball
* `log_sound`      **if x is in the ball a, and `log` of a gives a ball, then x > 0 and log x is in it**

`check.sh` compares the balls with those of the runtime.
-/
import EdoxaProofs.QuickLog
namespace Edoxa.Ball
open Lean.Grind
set_option exponentiation.threshold 400

/-! ### The model -/

/-- log x 2^256 for x = 2^k A / 2^256, from T for t. -/
def logPart256 (A : Nat) (k : Int) (T : Nat) : Option Int :=
  let d : Int := (high256 A (expPart256 T) : Nat) - 2 ^ 254
  if T < 23 * 2 ^ 251 ∧ d.natAbs < 2 ^ 144 then
    let H : Int := (k.natAbs * logTwo320 / 2 ^ 64 : Nat)
    some ((if k < 0 then -H else H) - T + 4 * (d - (d.natAbs / 2 ^ 80 * (d.natAbs / 2 ^ 80) / 2 ^ 95 : Nat)))
  else none

/-- log of m 2^e, m > 0, if it is for this: next to 1 too few digits are left. -/
def log256 (m : Nat) (e p : Int) : Option Ball :=
  let k := len m + e
  if 4 ≤ p ∧ p ≤ 244 ∧ len m ≤ 256 ∧ -2 ^ 40 ≤ e ∧ e ≤ 2 ^ 40 ∧ k.natAbs ≤ 2 ^ 20 ∧ ¬ (k = 1 ∧ m = 2 ^ (len m - 1).toNat) then
    let A := m * 2 ^ (256 - len m).toNat
    let top := A / 2 ^ 128
    match (logPart top 0 (logGuess top)).bind fun t => logPart256 A k ((-t).toNat * 2 ^ 128) with
    | some z => if p + 12 ≤ len z.natAbs then some { m := z, r := 240, e := -256 } else none
    | none => none
  else none

/-- With 128 bits, or else with 256. -/
def anyLog (x : Ball) (p : Int) : Option Ball := match if len x.r ≤ 32 then quickLog x.m.toNat x.e p else none with
  | some z => some z
  | none => log256 x.m.toNat x.e p

/-- `log`. -/
def log (x : Ball) (p : Int) : Result Ball :=
  if x.m + x.r ≤ 0 then .error .negative
  else if x.m ≤ x.r then .error .tooFew
  else match anyLog x p with
    | some z => do
      let z ← round z (p + 8)
      logRest x z p
    | none => logLong x p

/-! ### The number from t -/

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false

/-- The square of d, cut off. -/
theorem square_cut256 {n : Nat} (l : n < 2 ^ 144) :
    n / 2 ^ 80 * (n / 2 ^ 80) / 2 ^ 95 * 2 ^ 255 ≤ n * n ∧ n * n ≤ (n / 2 ^ 80 * (n / 2 ^ 80) / 2 ^ 95 + 2) * 2 ^ 255 := by
  have e := Nat.div_add_mod n (2 ^ 80)
  have m := Nat.mod_lt n (Nat.two_pow_pos 80)
  have q0 : n / 2 ^ 80 ≤ 2 ^ 64 := by omega
  generalize n / 2 ^ 80 = q at *
  generalize n % 2 ^ 80 = r at *
  have nn : n * n = q * q * 2 ^ 160 + q * r * 2 ^ 81 + r * r := by rw [← e]; grind
  have a : q * r ≤ 2 ^ 64 * 2 ^ 80 := Nat.mul_le_mul q0 (Nat.le_of_lt m)
  have b : r * r ≤ 2 ^ 80 * 2 ^ 80 := Nat.mul_le_mul (Nat.le_of_lt m) (Nat.le_of_lt m)
  rw [nn]
  generalize q * q = x at *
  generalize q * r = y at *
  generalize r * r = z at *
  omega

/-- The number Q for the square of D. -/
theorem square_near256 {h : K} (u : Unit 256 h) {D : Int} (l : D.natAbs < 2 ^ 144) :
    val h (D.natAbs / 2 ^ 80 * (D.natAbs / 2 ^ 80) / 2 ^ 95) / 2 ≤ (D : K) * h * ((D : K) * h) ∧
    (D : K) * h * ((D : K) * h) ≤ val h (D.natAbs / 2 ^ 80 * (D.natAbs / 2 ^ 80) / 2 ^ 95) / 2 + h := by
  have o := u.one
  have hp := Std.le_of_lt u.pos
  obtain ⟨a, b⟩ := square_cut256 l
  have sq : (((D.natAbs * D.natAbs : Nat) : Int) : K) = (D : K) * (D : K) := by
    rw [show ((D.natAbs * D.natAbs : Nat) : Int) = D * D from Int.natAbs_mul_self, Ring.intCast_mul]
  generalize D.natAbs / 2 ^ 80 * (D.natAbs / 2 ^ 80) / 2 ^ 95 = Q at *
  have a := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u a) hp
  have b := OrderedRing.mul_le_mul_of_nonneg_right (val_mono u b) hp
  have sv : val h (D.natAbs * D.natAbs) * h = (D : K) * h * ((D : K) * h) := by
    show (((D.natAbs * D.natAbs : Nat) : Int) : K) * h * h = _
    rw [sq]; grind
  have hh : (2 : K) ^ 255 * h = 1 / 2 := by grind
  rw [sv, val_mul h Q, cast_nat_pow, Semiring.mul_assoc, hh] at a
  rw [sv, val_mul h (Q + 2), cast_nat_pow, Semiring.mul_assoc (val h (Q + 2)), hh, val_add,
    show val h 2 = 2 * h by unfold val; rw [show (((2 : Nat) : Int) : K) = 2 from Ring.intCast_ofNat 2]] at b
  constructor <;> grind

/-- k log 2 -/
theorem log_multiple256 {h : K} (u : Unit 256 h) (k : Int) :
    -h ≤ (((if k < 0 then -((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int)) : Int) : K) * h - (k : K) * tableL320 ∧
    (((if k < 0 then -((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int)) : Int) : K) * h - (k : K) * tableL320 ≤ h := by
  have o := u.one
  have p := pow_pos (K := K) 64
  generalize hn : k.natAbs = n
  have tl : ((n : Int) : K) * tableL320 * 2 ^ 64 = val h (n * logTwo320) := by
    have c : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = h := by
      have a : (2 : K) ^ (-320 : Int) * 2 ^ (64 : Nat) = 2 ^ (-(256 : Nat) : Int) := by
        rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
      have b : (2 : K) ^ (-(256 : Nat) : Int) * 2 ^ 256 = 1 := by rw [Field.zpow_neg_natCast]; grind
      rw [a]; grind
    unfold tableL320 val
    rw [Int.natCast_mul n, Ring.intCast_mul, ← c]; grind
  have a := val_mono u (Nat.div_mul_le_self (n * logTwo320) (2 ^ 64))
  have b := val_mono u (show n * logTwo320 ≤ (n * logTwo320 / 2 ^ 64 + 1) * 2 ^ 64 by omega)
  generalize n * logTwo320 / 2 ^ 64 = H at *
  rw [← tl, val_mul, cast_nat_pow] at a b
  rw [val_add, val_one] at b
  have a := le_of_mul p a
  have b := le_of_mul p b
  have e : ((H : Int) : K) * h = val h H := rfl
  split
  · rw [show (k : K) = -((n : Int) : K) by rw [← Ring.intCast_neg]; congr 1; omega, Ring.intCast_neg]
    constructor <;> grind
  · rw [show (k : K) = ((n : Int) : K) by congr 1; omega]
    constructor <;> grind

/-- The errors together: m = A / 2^256, E = e^t, P and z the numbers computed for E / 4 and m E / 4, and S = e^s. -/
theorem log_errors256 {e : K → K} (he : IsExp e) (ar : Archimedean K) {h m E P z s r q : K} (hp : 0 < h) (hh : 115792089237316195423570985008687907853269984665640564039457584007913129639936 * h = 1)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (p1 : -(194 * h) ≤ 4 * P - E) (p2 : 4 * P - E ≤ 194 * h) (n1 : m * P - 7 * h ≤ z) (n2 : z ≤ m * P)
    (hs : m * E = e s * r) (r1 : 1 - 2 * h ≤ r) (r2 : r ≤ 1 + 2 * h) (d1 : -(1 / 5192296858534827628530496329220096) ≤ z - 1 / 4) (d2 : z - 1 / 4 ≤ 1 / 5192296858534827628530496329220096)
    (q1 : q / 2 ≤ (z - 1 / 4) * (z - 1 / 4)) (q2 : (z - 1 / 4) * (z - 1 / 4) ≤ q / 2 + h) :
    -(237 * h) ≤ 4 * (z - 1 / 4) - 4 * q - s ∧ 4 * (z - 1 / 4) - 4 * q - s ≤ 237 * h := by
  -- what is needed of the size of h
  have h1 : h ≤ 1 / 1000000 := by grind
  have h2 : 1 / 5192296858534827628530496329220096 * 4 + 227 * h ≤ 1 / 162259276829213363391578010288128 := by grind
  have cube : 2 * (1 / 162259276829213363391578010288128 * (1 / 162259276829213363391578010288128) * (1 / 162259276829213363391578010288128)) ≤ h := by grind
  clear hh
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left (show E - 194 * h ≤ 4 * P by grind) m0
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left (show 4 * P ≤ E + 194 * h by grind) m0
  have a3 := OrderedRing.mul_le_mul_of_nonneg_right m1 (Std.le_of_lt hp)
  have w1 : -(222 * h) ≤ 4 * z - m * E := by grind
  have w2 : 4 * z - m * E ≤ 222 * h := by grind
  rw [hs] at w1 w2
  have S0 := exp_pos he s
  obtain ⟨d', hd⟩ : ∃ d', d' = e s - 1 := ⟨_, rfl⟩
  generalize hS : e s = S at *
  clear a1 a2 a3 hs p1 p2 n1 n2 m0 m1
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left r1 (Std.le_of_lt S0)
  have b2 := OrderedRing.mul_le_mul_of_nonneg_left r2 (Std.le_of_lt S0)
  have b3 := OrderedRing.mul_le_mul_of_nonneg_left (show h ≤ 1 / 1000000 from h1) (Std.le_of_lt S0)
  have S2 : S ≤ 2 := by grind
  have b4 := OrderedRing.mul_le_mul_of_nonneg_right S2 (Std.le_of_lt hp)
  obtain ⟨d, hz⟩ : ∃ d, d = 4 * (z - 1 / 4) := ⟨_, rfl⟩
  have c1 : -(227 * h) ≤ d' - d := by grind
  have c2 : d' - d ≤ 227 * h := by grind
  clear b1 b2 b3 b4 w1 w2 r1 r2 S2 S0
  have l1 : -(1 / 162259276829213363391578010288128) ≤ d' := by grind
  have l2 : d' ≤ 1 / 162259276829213363391578010288128 := by grind
  have k := log_small he ar (s := s) (d := d') (c := 1 / 162259276829213363391578010288128) (by grind) l1 l2 (by grind)
  have f := mul_bound (a := d' - d) (b := d' + d) (A := 227 * h) (B := 1 / 1000) c1 c2 (by grind) (by grind)
  have g : (d' - d) * (d' + d) = d' * d' - d * d := by grind
  rw [g] at f
  have dd : (z - 1 / 4) * (z - 1 / 4) = d * d / 16 := by grind
  rw [dd] at q1 q2
  have k : -h ≤ _ ∧ _ ≤ h := And.intro (Std.le_trans (by grind) k.1) (Std.le_trans k.2 cube)
  rw [← hz]
  clear cube dd g hz h1 h2 hS hd l1 l2 d1 d2
  constructor <;> grind

/-- The number is near v = log x, whatever T is. -/
theorem guess_free256 {e : K → K} (he : IsExp e) (ar : Archimedean K) {h : K} (u : Unit 256 h) {A : Nat} (hA : A ≤ 2 ^ 256) {k : Int}
    (hk : k.natAbs ≤ 2 ^ 20) {T : Nat} {z : Int} (r : logPart256 A k T = some z) {v : K} (hv : e v = val h A * 2 ^ k) :
    -(240 * h) ≤ (z : K) * h - v ∧ (z : K) * h - v ≤ 240 * h := by
  have o := u.one
  have hp := u.pos
  unfold logPart256 at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨ht, hd⟩ := g
  cases r
  obtain ⟨p1, p2, -, -⟩ := part256_near he u ht
  obtain ⟨z1, z2⟩ := powers_near he u (table_log320 he u) k (by omega)
  have n := high256_near u A (expPart256 T)
  have A0 := val_nonneg u A
  have A1 := val_mono u hA
  rw [val_all u] at A1
  have es := he.add (v + val h T - (k : K) * tableL320) ((k : K) * tableL320)
  rw [show v + val h T - (k : K) * tableL320 + (k : K) * tableL320 = v + val h T by grind, he.add, hv] at es
  have q := zpow_pos (K := K) k
  have qi : (2 : K) ^ k * 2 ^ (-k) = 1 := by rw [← Field.zpow_add two_ne, Int.add_right_neg, Field.zpow_zero]
  have qp := zpow_pos (K := K) (-k)
  have r1 := OrderedRing.mul_le_mul_of_nonneg_right z1 (Std.le_of_lt qp)
  have r2 := OrderedRing.mul_le_mul_of_nonneg_right z2 (Std.le_of_lt qp)
  have es : val h A * e (val h T) = e (v + val h T - (k : K) * tableL320) * (e ((k : K) * tableL320) * 2 ^ (-k)) := by grind
  rw [show (2 : K) ^ k * (1 - 2 * h) * 2 ^ (-k) = 1 - 2 * h by grind] at r1
  rw [show (2 : K) ^ k * (1 + 2 * h) * 2 ^ (-k) = 1 + 2 * h by grind] at r2
  have dv : (((high256 A (expPart256 T) : Nat) - 2 ^ 254 : Int) : K) * h = val h (high256 A (expPart256 T)) - 1 / 4 := by
    rw [Ring.intCast_sub, cast_pow]; unfold val; grind
  have sq := square_near256 u hd
  have kl := log_multiple256 u k
  generalize (if k < 0 then -((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int) else ((k.natAbs * logTwo320 / 2 ^ 64 : Nat) : Int)) = H at *
  have dl : ((high256 A (expPart256 T) : Nat) - 2 ^ 254 : Int) ≤ 2 ^ 144 ∧ -2 ^ 144 ≤ ((high256 A (expPart256 T) : Nat) - 2 ^ 254 : Int) := by omega
  have e1 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) dl.1) (Std.le_of_lt hp)
  have e2 := OrderedRing.mul_le_mul_of_nonneg_right (le_cast (K := K) dl.2) (Std.le_of_lt hp)
  rw [Ring.intCast_neg, cast_pow] at e2
  rw [cast_pow] at e1
  have hh : 115792089237316195423570985008687907853269984665640564039457584007913129639936 * h = 1 := by grind
  rw [show (2 : K) ^ 144 * h = 1 / 5192296858534827628530496329220096 by grind] at e1
  rw [show -(2 : K) ^ 144 * h = -(1 / 5192296858534827628530496329220096) by grind] at e2
  generalize ((high256 A (expPart256 T) : Nat) - 2 ^ 254 : Int) = D at *
  generalize D.natAbs / 2 ^ 80 * (D.natAbs / 2 ^ 80) / 2 ^ 95 = Q at *
  have goal : ((H - (T : Int) + 4 * (D - (Q : Int)) : Int) : K) * h = (H : K) * h - val h T + 4 * ((D : K) * h) - 4 * val h Q := by
    rw [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_sub, show ((4 : Int) : K) = 4 from Ring.intCast_ofNat 4]
    unfold val; grind
  rw [goal]
  rw [dv] at sq e1 e2 ⊢
  have all := log_errors256 he ar hp hh A0 A1 p1 p2 n.1 n.2 es r1 r2 e2 e1 sq.1 sq.2
  clear goal dv sq e1 e2 es r1 r2 z1 z2 n p1 p2 A0 A1 q qi qp hh o hv
  constructor <;> grind

/-! ### log x -/

theorem log_near256 {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {m : Nat} (hm : 0 < m) {f p : Int} {c : Ball}
    (r : log256 m f p = some c) : Holds (ln (((m : Int) : K) * 2 ^ f)) c := by
  have pos : 0 < ((m : Int) : K) * 2 ^ f := by
    have := lt_cast (K := K) (show (0 : Int) < m by omega)
    rw [Ring.intCast_zero] at this
    exact mul_pos this (zpow_pos f)
  unfold log256 at r
  dsimp only at r
  split at r
  case isFalse => cases r
  next g =>
  obtain ⟨-, -, lm, -, -, hk, -⟩ := g
  split at r
  case h_2 => cases r
  next z hz =>
  split at r
  case isFalse => cases r
  cases r
  have u := unit_of (K := K) (n := 256) (by decide)
  generalize hu : (2 : K) ^ (-(256 : Nat) : Int) = h at u
  have l0 := len_nonneg m
  have hA : m * 2 ^ (256 - len m).toNat ≤ 2 ^ 256 := by
    have := Nat.mul_le_mul_right (2 ^ (256 - len m).toNat) (Nat.le_of_lt (lt_len m))
    rw [← Nat.pow_add, show (len m).toNat + (256 - len m).toNat = 256 by omega] at this
    exact this
  have hv : e (ln (((m : Int) : K) * 2 ^ f)) = val h (m * 2 ^ (256 - len m).toNat) * 2 ^ (len m + f) := by
    rw [hl _ pos, val_mul, cast_nat_pow]
    unfold val
    rw [← hu, ← Field.zpow_natCast]
    have a : (2 : K) ^ (-(256 : Nat) : Int) * 2 ^ (((256 - len m).toNat : Nat) : Int) * 2 ^ (len m + f) = 2 ^ f := by
      rw [← Field.zpow_add two_ne, ← Field.zpow_add two_ne]; congr 1; omega
    rw [← a]; grind
  obtain ⟨t, -, hz⟩ := Option.bind_eq_some_iff.mp hz
  have n := guess_free256 he ar u hA hk hz hv
  unfold Holds
  dsimp only
  rw [show (-256 : Int) = (-(256 : Nat) : Int) by rfl, hu, Ring.intCast_sub, Ring.intCast_add, show (((240 : Nat) : Int) : K) = 240 from Ring.intCast_ofNat 240]
  constructor <;> grind

theorem any_log_near {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {x c : Ball} (hm : 0 < x.m.toNat) {p : Int}
    (r : anyLog x p = some c) : Holds (ln (((x.m.toNat : Int) : K) * 2 ^ x.e)) c := by
  unfold anyLog at r
  split at r
  · next y hy =>
    cases r
    split at hy
    · exact log_near_quick he ar hl hm hy
    · cases hy
  · exact log_near256 he ar hl hm r

/-- **The ball of `log` holds log x**, for each x in the ball it was given; and all these are above 0. -/
theorem log_sound {e ln : K → K} (he : IsExp e) (ar : Archimedean K) (hl : IsLog e ln) {x : K} {a c : Ball} {p : Int} (hp : 0 < p)
    (hx : Holds x a) (r : log a p = .ok c) : 0 < x ∧ Holds (ln x) c := by
  unfold log at r
  split at r
  · cases r
  split at r
  · cases r
  next h1 =>
  split at r
  · next z hz =>
    obtain ⟨y, hy, r⟩ := bind_ok r
    have n := any_log_near he ar hl (by omega) hz
    rw [show ((a.m.toNat : Nat) : Int) = a.m by omega] at n
    exact logRest_sound he ar hl h1 hx (round_sound n hy) r
  · exact logLong_sound he ar hl hp hx r

end
end Edoxa.Ball
