/-
The sums that `exp`, `log`, `sin`, `cos`, `arctan` and `precise_pi` of lib/precise_reals.edoxa do with numbers of 64 bits: exponents, places,
numbers of bits and of terms. None of them overflows. (Ball.lean, "Exponents", has the same for the operations in C++, which refuse a ball whose
exponent is beyond `maxExponent`.)

Without this an overflow would stop the program with the message "integer overflow"; in a program compiled with --wrap-ints it would go unnoticed.

`TermsFit`, `SplitFit`, `ExpPiecesFit`, `SinPiecesFit` and `NearFit` go through the same steps as `terms`, `split`, `expPieces`, `sinPieces` and the
functions `logNear`, `arctanNear` and `piNear`, and say of each sum on the way that it fits.

* `exp_fits`, `sin_fits`, `log_fits`, `arctan_fits`, `pi_fits`, `cube_fits`

Assumed: up to 2^20 bits, as `approximate` allows; an exponent up to `maxExponent`; and integers of less than 2^33 bits (the runtime allows 2^31).
-/
import EdoxaProofs.PrecisePi
namespace Edoxa.Ball

/-- A number of bits that one of the functions may be asked for: 2^20, or a little more if another function asks. -/
def Few (p : Int) : Prop := 0 < p ∧ p ≤ 2 ^ 20 + 2 ^ 8

theorem len_most {n k : Nat} (h : n < 2 ^ k) : len n ≤ k := by
  rcases Nat.eq_zero_or_pos n with z | z
  · subst z; simp [len]
  · have l := len_le z
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt l.1 h)
    omega

theorem len_few {p : Int} (h : Few p) : 0 ≤ len p.toNat ∧ len p.toNat ≤ 21 := by
  unfold Few at h
  exact ⟨len_nonneg _, len_most (k := 21) (by omega)⟩

/-- The length of an exponent. -/
theorem len_exponent {k : Int} (h : Fits k) : 0 ≤ len k.natAbs ∧ len k.natAbs ≤ 64 := by
  unfold Fits at h
  exact ⟨len_nonneg _, len_most (k := 64) (by omega)⟩

/-! ### Series -/

/-- The sums of `terms`. -/
def TermsFit (f : Nat → Nat) (q w : Int) (i : Nat) (l : Int) : Prop :=
  let l1 := l + len (f i) - 1
  Fits (f i) ∧ Fits (l + len (f i)) ∧ Fits l1 ∧ Fits (q * i) ∧ Fits (q * i + l1) ∧
    if w ≤ q * i + l1 ∨ w ≤ q * i ∨ q ≤ 0 then True else Fits ((i : Int) + 1) ∧ TermsFit f q w (i + 1) l1
termination_by (w - q * i).toNat
decreasing_by
  rw [Int.natCast_add, Int.mul_add]; omega

/-- They fit, and there are at most w terms. -/
theorem terms_fit {f : Nat → Nat} (hf : ∀ j, 0 < j → j ≤ 2 ^ 23 → 0 < f j ∧ f j < 2 ^ 50) {q w : Int} (q1 : 1 ≤ q) (q2 : q ≤ 2 ^ 25)
    (w2 : w ≤ 2 ^ 23) (i : Nat) (hi : 1 ≤ i) (l : Int) (l0 : 0 ≤ l) (h : q * (i - 1) + l < w) :
    TermsFit f q w i l ∧ (terms f q w i l : Int) ≤ w := by
  have a : (i : Int) - 1 ≤ q * (i - 1) := by
    have := Int.mul_le_mul_of_nonneg_right q1 (show (0 : Int) ≤ i - 1 by omega)
    omega
  have b : q * i = q * (i - 1) + q := by rw [Int.mul_sub]; omega
  have g := hf i hi (by omega)
  have g1 := len_le g.1
  have g2 := len_most g.2
  unfold TermsFit terms
  dsimp only
  generalize q * ((i : Int) - 1) = t at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Fits; omega
  · unfold Fits; omega
  · unfold Fits; omega
  · unfold Fits; omega
  · unfold Fits; omega
  · split
    · trivial
    · next c =>
      refine ⟨by unfold Fits; omega, (terms_fit hf q1 q2 w2 (i + 1) (by omega) _ (by omega) ?_).1⟩
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega]; omega
  · split
    · omega
    · next c =>
      refine (terms_fit hf q1 q2 w2 (i + 1) (by omega) _ (by omega) ?_).2
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega]; omega
termination_by (w - q * i).toNat
decreasing_by
  all_goals rw [Int.natCast_add, Int.mul_add]; omega

/-- The sums of `split`, for the terms a+1 to a+n. -/
def SplitFit (b a n : Nat) : Prop :=
  if n ≤ 1 then Fits ((a : Int) + 1)
  else Fits ((a : Int) + ((a + n : Nat) : Int)) ∧ Fits (((n - n / 2 : Nat) : Int)) ∧ Fits ((b * (n - n / 2) : Nat) : Int) ∧
    SplitFit b a (n / 2) ∧ SplitFit b (a + n / 2) (n - n / 2)
termination_by n

theorem split_fits {b m : Nat} (hb : b * m ≤ 2 ^ 62) (hm : m ≤ 2 ^ 30) (a n : Nat) (h : a + n ≤ m) : SplitFit b a n := by
  unfold SplitFit
  split
  · unfold Fits; omega
  · have : b * (n - n / 2) ≤ b * m := Nat.mul_le_mul_left _ (by omega)
    exact ⟨by unfold Fits; omega, by unfold Fits; omega, by unfold Fits; omega, split_fits hb hm _ _ (by omega), split_fits hb hm _ _ (by omega)⟩
termination_by n

/-- The sums of `series`. -/
def SeriesFit (b n : Nat) (w : Int) : Prop := Fits ((b * n : Nat) : Int) ∧ Fits (-((b * n : Nat) : Int)) ∧ Fits (-w) ∧ SplitFit b 0 n

theorem series_fits {b n : Nat} {w : Int} (hb : b ≤ 2 ^ 25) (hn : (n : Int) ≤ w) (hw : w ≤ 2 ^ 23) : SeriesFit b n w := by
  have : b * n ≤ 2 ^ 25 * 2 ^ 23 := Nat.mul_le_mul hb (by omega)
  exact ⟨by unfold Fits; omega, by unfold Fits; omega, by unfold Fits; omega, split_fits (m := n) (by omega) (by omega) _ _ (by omega)⟩

/-! ### Pieces -/

/-- A piece h of y < 2^(w - a), with its b - w last digits cut off, has at most b - a digits; and the rest is below 2^(w - b). -/
theorem piece_len {y a w b : Nat} (hy : y * 2 ^ a < 2 ^ w) (hb : b ≤ w) :
    (y / 2 ^ (w - b) ≠ 0 → a ≤ (b : Int) - len (y / 2 ^ (w - b))) ∧ (y - y / 2 ^ (w - b) * 2 ^ (w - b)) * 2 ^ b < 2 ^ w := by
  have dm := Nat.div_add_mod y (2 ^ (w - b))
  have ml := Nat.mod_lt y (Nat.two_pow_pos (w - b))
  rw [Nat.mul_comm] at dm
  generalize y / 2 ^ (w - b) = h at *
  have pw : 2 ^ w = 2 ^ (w - b) * 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨fun h0 => ?_, by rw [pw]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos b)⟩
  have l := len_le (show 0 < h by omega)
  have : h * 2 ^ a < 2 ^ b := by
    have : h * 2 ^ (w - b) * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (w - b)) ?_
    rw [← pw, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (w - b)) h]
    omega
  have : 2 ^ ((len h - 1).toNat + a) < 2 ^ b := by
    rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l.1) this
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp this
  omega

theorem below_places {y a w : Nat} (hy : y * 2 ^ a < 2 ^ w) (y0 : y ≠ 0) : a < w := by
  have : 1 * 2 ^ a ≤ y * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)

/-- The sums of `first_piece`. -/
def FirstFit (a w b : Nat) : Prop := Fits ((a : Int) + 8) ∧ Fits (3 * (a : Int)) ∧ Fits ((b : Int) - w) ∧ Fits ((w : Int) - b)

/-- The sums of `exp_pieces`. -/
def ExpPiecesFit (y a w : Nat) : Prop :=
  if y = 0 then True
  else
    let b := Min.min w (Max.max (a + 8) (3 * a))
    let h := y / 2 ^ (w - b)
    let q := (b : Int) - len h
    FirstFit a w b ∧ (h ≠ 0 → Fits q ∧ TermsFit (fun k => k) q w 1 0 ∧ SeriesFit b (terms (fun k => k) q w 1 0) w) ∧
      ExpPiecesFit (y - h * 2 ^ (w - b)) b w
termination_by if y = 0 then 0 else w - a + 1
decreasing_by
  rename_i y0
  rw [ite_eq_right y0]
  split
  · omega
  · next n =>
    have : a < w := by
      apply Classical.byContradiction
      intro c
      apply n
      rw [show w - Min.min w (Max.max (a + 8) (3 * a)) = 0 by omega]
      simp
    omega

theorem exp_pieces_fit {w : Nat} (w2 : w ≤ 2 ^ 23) (y a : Nat) (ha : 1 ≤ a) (hy : y * 2 ^ a < 2 ^ w) : ExpPiecesFit y a w := by
  unfold ExpPiecesFit
  split
  · trivial
  next y0 =>
  dsimp only
  have aw := below_places hy y0
  have hab : a < Min.min w (Max.max (a + 8) (3 * a)) := by omega
  have hbw : Min.min w (Max.max (a + 8) (3 * a)) ≤ w := by omega
  generalize Min.min w (Max.max (a + 8) (3 * a)) = b at *
  have p := piece_len hy hbw
  refine ⟨?_, fun h0 => ?_, exp_pieces_fit w2 _ b (by omega) p.2⟩
  · unfold FirstFit Fits; omega
  · have q := p.1 h0
    have l0 := len_nonneg (y / 2 ^ (w - b))
    generalize len (y / 2 ^ (w - b)) = l at *
    have t := terms_fit (f := fun k => k) (fun j j0 j1 => ⟨j0, by omega⟩) (q := b - l) (w := w) (by omega) (by omega) (by omega) 1 (by omega) 0 (by omega) (by omega)
    exact ⟨by unfold Fits; omega, t.1, series_fits (by omega) t.2 (by omega)⟩
termination_by if y = 0 then 0 else w - a + 1
decreasing_by
  rw [ite_eq_right ‹¬y = 0›]
  split <;> omega

/-- The sums of `sin_pieces`, where `terms` has v - a as its number of bits. -/
def SinPiecesFit (y a v : Nat) : Prop :=
  if y = 0 then True
  else
    let b := Min.min v (Max.max (a + 8) (3 * a))
    let h := y / 2 ^ (v - b)
    let q := (b : Int) - len h
    FirstFit a v b ∧ Fits ((v : Int) - a) ∧
      (h ≠ 0 → Fits q ∧ Fits (2 * q) ∧ TermsFit sinTerm (2 * q) (v - a) 1 0 ∧ SeriesFit (2 * b) (terms sinTerm (2 * q) (v - a) 1 0) (v - a)) ∧
      SinPiecesFit (y - h * 2 ^ (v - b)) b v
termination_by if y = 0 then 0 else v - a + 1
decreasing_by
  rename_i y0
  rw [ite_eq_right y0]
  split
  · omega
  · next n =>
    have : a < v := by
      apply Classical.byContradiction
      intro c
      apply n
      rw [show v - Min.min v (Max.max (a + 8) (3 * a)) = 0 by omega]
      simp
    omega

theorem sinTerm_fits (j : Nat) (j0 : 0 < j) (j1 : j ≤ 2 ^ 23) : 0 < sinTerm j ∧ sinTerm j < 2 ^ 50 := by
  refine ⟨sinTerm_pos j j0, ?_⟩
  unfold sinTerm
  have : 2 * j * (2 * j + 1) ≤ 2 ^ 24 * (2 ^ 24 + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem sin_pieces_fit {v : Nat} (v2 : v ≤ 2 ^ 23) (y a : Nat) (ha : 1 ≤ a) (hy : y * 2 ^ a < 2 ^ v) : SinPiecesFit y a v := by
  unfold SinPiecesFit
  split
  · trivial
  next y0 =>
  dsimp only
  have aw := below_places hy y0
  have hab : a < Min.min v (Max.max (a + 8) (3 * a)) := by omega
  have hbw : Min.min v (Max.max (a + 8) (3 * a)) ≤ v := by omega
  generalize Min.min v (Max.max (a + 8) (3 * a)) = b at *
  have p := piece_len hy hbw
  refine ⟨?_, by unfold Fits; omega, fun h0 => ?_, sin_pieces_fit v2 _ b (by omega) p.2⟩
  · unfold FirstFit Fits; omega
  · have q := p.1 h0
    have l0 := len_nonneg (y / 2 ^ (v - b))
    generalize len (y / 2 ^ (v - b)) = l at *
    have t := terms_fit sinTerm_fits (q := 2 * (b - l)) (w := v - a) (by omega) (by omega) (by omega) 1 (by omega) 0 (by omega) (by omega)
    exact ⟨by unfold Fits; omega, by unfold Fits; omega, t.1, series_fits (by omega) t.2 (by omega)⟩
termination_by if y = 0 then 0 else v - a + 1
decreasing_by
  rw [ite_eq_right ‹¬y = 0›]
  split <;> omega

/-! ### The functions

m and r are the numbers of the ball, e is its exponent, p the number of bits. -/

/-- The length of a number and its exponent, the first sum of each function. -/
theorem size_fits {n : Nat} {e : Int} (hn : Short (len n)) (he : Small e) : Fits (len n + e) := by
  simp only [Short, Small, Fits, maxExponent] at *; omega

/-- `exp`. The algorithm is only used if the number is below 2^61. -/
theorem exp_fits {m r : Nat} {e p : Int} (hm : Short (len m)) (hr : Short (len r)) (he : Small e) (hp : Few p) :
    let b := len m + e
    Fits b ∧ Fits (len r + e) ∧ Fits (e + 1) ∧ (b ≤ 61 →
      let s := Max.max 0 (b + 16)
      let w := p + s + 2 * len p.toNat + 8
      Fits (b + 16) ∧ Fits (p + s) ∧ Fits (p + s + 2 * len p.toNat) ∧ Fits w ∧ Fits (e - s) ∧ Fits (e - s + w) ∧ Fits (s - b) ∧ Fits (1 - w) ∧
        ExpPiecesFit (shift m (e - s + w)) (s - b).toNat w.toNat) := by
  have l := len_few hp
  have b1 := size_fits hm he
  have b2 := size_fits hr he
  dsimp only
  refine ⟨b1, b2, ?_, fun hb => ?_⟩
  · simp only [Small, Fits, maxExponent] at *; omega
  · have pc : ExpPiecesFit (shift m (e - Max.max 0 (len m + e + 16) + (p + Max.max 0 (len m + e + 16) + 2 * len p.toNat + 8)))
        (Max.max 0 (len m + e + 16) - (len m + e)).toNat (p + Max.max 0 (len m + e + 16) + 2 * len p.toNat + 8).toNat := by
      simp only [Few] at hp
      exact exp_pieces_fit (by omega) _ _ (by omega) (shift_small (by omega))
    simp only [Few, Short, Small, Fits, maxExponent] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pc⟩ <;> omega

/-- `sin_cos`, for `sin` and `cos`: the sums for a small angle, and those for others, up to 2^(2^20). -/
theorem sin_fits {m r : Nat} {e p : Int} (hm : Short (len m)) (hr : Short (len r)) (he : Small e) (hp : Few p) :
    let b := len m + e
    Fits b ∧ Fits (len r + e) ∧ (b ≤ 1048576 →
      Fits (2 * b) ∧ Fits (-p - 8) ∧ Fits (b - p) ∧ Fits (b - p - 8) ∧ (¬2 * b ≤ -p - 8 →
        let k := Max.max 0 (b + 8)
        let w := p + 2 * k + 2 * len p.toNat + 8
        let a := k - b
        let v := w + a
        Fits (b + 8) ∧ Fits (p + 2 * k) ∧ Fits (p + 2 * k + 2 * len p.toNat) ∧ Fits w ∧ Fits a ∧ Fits v ∧ Fits (-v) ∧ Fits (e - k) ∧ Fits (e - k + v) ∧
          SinPiecesFit (shift m (e - k + v)) a.toNat v.toNat)) := by
  have l := len_few hp
  have b1 := size_fits hm he
  have b2 := size_fits hr he
  dsimp only
  refine ⟨b1, b2, fun hb => ⟨?_, ?_, ?_, ?_, fun hs => ?_⟩⟩
  · have := len_nonneg m; simp only [Small, Short, Fits, maxExponent] at *; omega
  · simp only [Few, Fits] at *; omega
  · have := len_nonneg m; simp only [Few, Small, Short, Fits, maxExponent] at *; omega
  · have := len_nonneg m; simp only [Few, Small, Short, Fits, maxExponent] at *; omega
  · have pc : SinPiecesFit (shift m (e - Max.max 0 (len m + e + 8) + (p + 2 * Max.max 0 (len m + e + 8) + 2 * len p.toNat + 8 + (Max.max 0 (len m + e + 8) - (len m + e)))))
        (Max.max 0 (len m + e + 8) - (len m + e)).toNat
        (p + 2 * Max.max 0 (len m + e + 8) + 2 * len p.toNat + 8 + (Max.max 0 (len m + e + 8) - (len m + e))).toNat := by
      simp only [Few] at hp
      exact sin_pieces_fit (by omega) _ _ (by omega) (shift_small (by omega))
    simp only [Few, Short, Small, Fits, maxExponent] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pc⟩ <;> omega

/-- `cube_of`, behind its tests. Here h is the radius after rounding, and f its exponent. -/
theorem cube_fits {h : Nat} {f : Int} (hh : Short (len h)) (hf : Small f) :
    Fits (len h + f) ∧ (len h + f ≤ -1 → -1152921504606846976 ≤ f → Fits (3 * f)) := by
  refine ⟨size_fits hh hf, fun a b => ?_⟩
  simp only [Short, Fits] at *; omega

/-- The numbers of bits w wanted and q used, on the way of `log_near`, `arctan_near` and `pi_near`: below c the first guess is taken, and d is
added to a third of w. All functions called on the way are asked for `Few` bits. -/
def NearFit (c d w : Nat) (q : Int) : Prop :=
  Few q ∧ if _h : w < c ∨ c < 4 then True else Fits ((w / 3 : Nat) + (d : Int)) ∧ Fits ((w / 3 : Nat) + (2 : Int)) ∧ NearFit c d (w / 3 + 2) ((w / 3 : Nat) + d)
termination_by w

theorem near_fits {c d : Nat} (hd : d ≤ 100) (d1 : 1 ≤ d) (w : Nat) (hw : w ≤ 2 ^ 21) {q : Int} (hq : Few q) : NearFit c d w q := by
  unfold NearFit
  refine ⟨hq, ?_⟩
  split
  · trivial
  · exact ⟨by unfold Fits; omega, by unfold Fits; omega, near_fits hd d1 _ (by omega) (by unfold Few; omega)⟩
termination_by w

/-- `log`, for m > 0: k is the exponent of the power of 2 next to the number. Then `log_near` asks `exp` for `Few` bits (`exp_fits`). -/
theorem log_fits {m : Nat} {e p : Int} (m0 : 0 < m) (hm : Short (len m)) (he : Small e) (hp : 0 < p ∧ p ≤ 2 ^ 20) :
    let b := len m
    Fits (b + e) ∧ Fits (b - 1) ∧ Fits (b + e - 1) ∧ ∀ k, k = b + e - 1 ∨ k = b + e →
      Fits (p + len k.natAbs) ∧ Fits (p + len k.natAbs + 8) ∧ NearFit 8 ((len k.natAbs).toNat + 10) p.toNat (p + len k.natAbs + 8) := by
  have b1 := size_fits hm he
  have l1 := (len_le m0).2
  have f1 : Fits (len m + e - 1) := by simp only [Short, Small, Fits, maxExponent] at *; omega
  refine ⟨b1, ?_, f1, fun k hk => ?_⟩
  · simp only [Short, Fits] at *; omega
  · have l := len_exponent (k := k) (by rcases hk with h | h <;> rw [h] <;> assumption)
    refine ⟨by unfold Fits; omega, by unfold Fits; omega, near_fits (by omega) (by omega) _ (by omega) (by unfold Few; omega)⟩

/-- `arctan`; then `arctan_near` asks `sin_cos` for `Few` bits (`sin_fits`). -/
theorem arctan_fits {m r : Nat} {e p : Int} (hm : Short (len m)) (hr : Short (len r)) (he : Small e) (hp : 0 < p ∧ p ≤ 2 ^ 20) :
    let b := len m + e
    let w := p + 2 * len p.toNat + 8
    Fits b ∧ Fits (len r + e) ∧ Fits (p + 2 * len p.toNat) ∧ Fits w ∧ Fits (-p - 8) ∧ Fits (2 * b) ∧ (2 * b ≤ -p - 8 → Fits (b - p) ∧ Fits (b - p - 8)) ∧
      NearFit 20 12 w.toNat w := by
  have l := len_few (p := p) (by unfold Few; omega)
  have l0 := len_nonneg m
  have n : NearFit 20 12 (p + 2 * len p.toNat + 8).toNat (p + 2 * len p.toNat + 8) :=
    near_fits (by omega) (by omega) _ (by omega) (by unfold Few; omega)
  dsimp only
  refine ⟨size_fits hm he, size_fits hr he, ?_, ?_, ?_, ?_, fun h => ?_, n⟩ <;> simp only [Short, Small, Fits, maxExponent] at * <;> omega

/-- `precise_pi`; then `pi_near` asks `sin_cos` for `Few` bits. -/
theorem pi_fits {p : Int} (hp : 0 < p ∧ p ≤ 2 ^ 20) :
    let w := p + 2 * len p.toNat + 8
    Fits (p + 2 * len p.toNat) ∧ Fits w ∧ NearFit 280 12 w.toNat w := by
  have l := len_few (p := p) (by unfold Few; omega)
  exact ⟨by unfold Fits; omega, by unfold Fits; omega, near_fits (by omega) (by omega) _ (by omega) (by unfold Few; omega)⟩

end Edoxa.Ball
