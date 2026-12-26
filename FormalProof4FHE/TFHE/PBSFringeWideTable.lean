module
public import FormalProof4FHE.TFHE.PBSFringeWidePeel
public import FormalProof4FHE.TFHE.PBSFringeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure

/-!
# Dual-slope geometric series, rational surcharge table, and certified Stage 3 bounds

- Slope 8 (`os.length ≤ 2921`): `os.length + i + 8 * e ≤ 3367` (`surcharge = (16 - i) / 2^e`).
- Slope 5 (`2921 < os.length ≤ 3025`): `os.length + i + 5 * e ≤ 3200`
  (`surcharge = (10 - i) / 2^e + 4 / 2^55`, matching `10 / 2^55` continuously at `2921`).
- Certified arbitrary-wiring stock TFHEpp thresholds:
  - Per-gate `≤ G / 2^40`: `per82` (`3,000`), `per84` (`3,000`), `per85` (`2,997`), `per86` (`2,985`),
    `arbitrary` (`42 ≤ d ≤ 84`, `3,000`).
  - Joint `≤ 1 / 2^40`: `joint77` (`2,941`), `joint78` (`2,938`), `joint` (`42 ≤ d ≤ 77`, `2,941`).
-/

section GeometricWide
variable {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n + 1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

theorem geometric8 {c : ℝ} {e i m : ℕ} (H : Charge.Fee d c) (hi : i < 8) (he : 35 ≤ e)
    (hlen : os.length ≤ 2921) (hh : os.length + i + 8 * e ≤ 3367) (hk : min os.length 253 ≤ m) :
    (F) os ≤ os.length * c + m * Rooted.extra 8 e i := by
  induction os generalizing e i with
  | nil =>
    simp only [Rooted.base bits t d rows, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    unfold Rooted.extra
    positivity
  | cons o ps ih =>
    have h5 : (o :: ps).length + 5 * e ≤ 3200 := by omega
    have h8 : (o :: ps).length + 8 * e ≤ 3367 := by omega
    have ht := boundedWide bits t d rows ps o H he h5 h8 hk
    rw [List.length_cons, Nat.cast_succ]
    rw [List.length_cons] at hlen hh hk
    by_cases hx : i + 1 < 8
    · exact Fringe.combine (Rooted.gain hx) (ih hx he (by omega) (by omega) (by omega)) ht
    · exact Fringe.combine (Rooted.rollover (show i + 1 = 8 by omega))
        (ih (by decide : 0 < 8) (Nat.le_succ_of_le he) (by omega) (by omega) (by omega)) ht

theorem geometric5 {c : ℝ} {e i m : ℕ} (H : Charge.Fee d c) (hi : i < 5) (he : 35 ≤ e) (he55 : e ≤ 55)
    (hh : os.length + i + 5 * e ≤ 3200) (hk : min os.length 253 ≤ m) :
    (F) os ≤ os.length * c + m * (Rooted.extra 5 e i + 4 / (2 : ℝ) ^ 55) := by
  induction os generalizing e i with
  | nil =>
    simp only [Rooted.base bits t d rows, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    unfold Rooted.extra
    positivity
  | cons o ps ih =>
    by_cases hlow : (o :: ps).length ≤ 2921
    · have h8 := geometric8 bits t d rows (o :: ps) H (e := 55) (i := 6) (by decide) (by decide)
        hlow (by omega) hk
      refine h8.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      unfold Rooted.extra
      have hpow : (1 : ℝ) / (2 : ℝ) ^ 55 ≤ 1 / (2 : ℝ) ^ e :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he55)
      have hge6 : (6 : ℝ) ≤ ((2 * 5 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * 5 - i)
      have h6 : 6 * (1 / (2 : ℝ) ^ 55) ≤ ((2 * 5 - i : ℕ) : ℝ) * (1 / (2 : ℝ) ^ e) :=
        mul_le_mul hge6 hpow (by positivity) (by positivity)
      have h10 : ((2 * 8 - 6 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ 55) = 10 * (1 / (2 : ℝ) ^ 55) := by norm_num
      linarith
    · have h5 : (o :: ps).length + 5 * e ≤ 3200 := by omega
      have h8 : (o :: ps).length + 8 * e ≤ 3367 := by omega
      have ht := boundedWide bits t d rows ps o H he h5 h8 hk
      rw [List.length_cons, Nat.cast_succ]
      rw [List.length_cons] at hlow hh hk
      by_cases hx : i + 1 < 5
      · have hcomb : (Rooted.extra 5 e (i + 1) + 4 / (2 : ℝ) ^ 55) + 1 / (2 : ℝ) ^ e =
            Rooted.extra 5 e i + 4 / (2 : ℝ) ^ 55 := by linarith [Rooted.gain (a := 5) (e := e) hx]
        exact Fringe.combine hcomb (ih hx he he55 (by omega) (by omega)) ht
      · have he_lt : e < 55 := by omega
        have hcomb : (Rooted.extra 5 (e + 1) 0 + 4 / (2 : ℝ) ^ 55) + 1 / (2 : ℝ) ^ e =
            Rooted.extra 5 e i + 4 / (2 : ℝ) ^ 55 := by
          linarith [Rooted.rollover (a := 5) (e := e) (show i + 1 = 5 by omega)]
        exact Fringe.combine hcomb
          (ih (by decide : 0 < 5) (Nat.le_succ_of_le he) (by omega) (by omega) (by omega)) ht

end GeometricWide

/-! ## Rational surcharge, per-gate price, total cost, and monotonicity -/

def surchargeWide (m : ℕ) : ℚ :=
  if m ≤ 2921 then ((16 - (3367 - m) % 8 : ℕ) : ℚ) * (1 / 2 ^ ((3367 - m) / 8))
  else ((10 - (3200 - m) % 5 : ℕ) : ℚ) * (1 / 2 ^ ((3200 - m) / 5)) + 4 / 2 ^ 55

def eachWide {d : ℕ} (Q : Margin.Quote d) (m : ℕ) : ℚ :=
  Charge.rate Q + 253 * surchargeWide m / (max m 253 : ℕ)

def costWide {d : ℕ} (Q : Margin.Quote d) (m : ℕ) : ℚ :=
  m * eachWide Q m

theorem fee_nonnegWide (m : ℕ) : 0 ≤ surchargeWide m := by
  unfold surchargeWide
  split_ifs <;> positivity

theorem posWide {d : ℕ} (Q : Margin.Quote d) (m : ℕ) : 0 ≤ eachWide Q m :=
  add_nonneg (Charge.nonnegative Q)
    (div_nonneg (mul_nonneg (by norm_num) (fee_nonnegWide m)) (by positivity))

theorem amountWide {d : ℕ} (Q : Margin.Quote d) (m : ℕ) :
    costWide Q m = m * Charge.rate Q + (min m 253 : ℕ) * surchargeWide m := by
  rw [costWide, eachWide, mul_add]
  by_cases h : m ≤ 253
  · rw [min_eq_left h, max_eq_right h]
    push_cast
    ring
  · have hm : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [min_eq_right (by omega), max_eq_left (by omega)]
    push_cast
    field_simp

theorem growthWide {m : ℕ} (hm : m < 3025) :
    16 * surchargeWide m ≤ 15 * surchargeWide (m + 1) := by
  unfold surchargeWide
  by_cases h1 : m < 2921
  · have hm1 : m ≤ 2921 := by omega
    have hm2 : m + 1 ≤ 2921 := by omega
    simp only [hm1, hm2, ↓reduceIte]
    set i := (3367 - m) % 8
    set e := (3367 - m) / 8
    have hi : i < 8 := Nat.mod_lt _ (by decide)
    by_cases h0 : i = 0
    · have hi' : (3367 - (m + 1)) % 8 = 7 := by omega
      have he' : e = (3367 - (m + 1)) / 8 + 1 := by omega
      rw [h0, hi', he', pow_succ]
      norm_num
      field_simp
      norm_num
    · have hi' : (3367 - (m + 1)) % 8 + 1 = i := by omega
      have he' : (3367 - (m + 1)) / 8 = e := by omega
      have hc : 16 * (16 - i) ≤ 15 * (16 - (3367 - (m + 1)) % 8) := by omega
      rw [he', ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · by_cases h2 : m = 2921
    · subst h2
      norm_num
    · have hm1 : ¬(m ≤ 2921) := by omega
      have hm2 : ¬(m + 1 ≤ 2921) := by omega
      simp only [hm1, hm2, ↓reduceIte]
      set i := (3200 - m) % 5
      set e := (3200 - m) / 5
      have hi : i < 5 := Nat.mod_lt _ (by decide)
      have he55 : e ≤ 55 := by omega
      have hpow55 : (1 : ℚ) / 2 ^ 55 ≤ 1 / 2 ^ e :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he55)
      by_cases h0 : i = 0
      · have hi' : (3200 - (m + 1)) % 5 = 4 := by omega
        have he' : e = (3200 - (m + 1)) / 5 + 1 := by omega
        rw [h0, hi', he']
        have hstep : (6 : ℚ) * (1 / 2 ^ ((3200 - (m + 1)) / 5)) =
            12 * (1 / 2 ^ ((3200 - (m + 1)) / 5 + 1)) := by rw [pow_succ]; ring
        have h10 : ((10 - 0 : ℕ) : ℚ) = 10 := by norm_num
        have h6 : ((10 - 4 : ℕ) : ℚ) = 6 := by norm_num
        rw [h10, h6, hstep]
        rw [← he'] at hstep ⊢
        linarith
      · have hi' : (3200 - (m + 1)) % 5 + 1 = i := by omega
        have he' : (3200 - (m + 1)) / 5 = e := by omega
        rw [he']
        have hsub : ((10 - (3200 - (m + 1)) % 5 : ℕ) : ℚ) = ((10 - i : ℕ) : ℚ) + 1 := by
          exact_mod_cast (by omega : 10 - (3200 - (m + 1)) % 5 = (10 - i) + 1)
        have hcoeff : (4 : ℚ) ≤ 15 - ((10 - i : ℕ) : ℚ) := by
          have : 4 + (10 - i) ≤ 15 := by omega
          have h' : (4 : ℚ) + ((10 - i : ℕ) : ℚ) ≤ 15 := by exact_mod_cast this
          linarith
        have hmul : 4 * (1 / (2 : ℚ) ^ 55) ≤ (15 - ((10 - i : ℕ) : ℚ)) * (1 / (2 : ℚ) ^ e) :=
          mul_le_mul hcoeff hpow55 (by positivity) (by linarith)
        rw [hsub]
        linarith

theorem successorWide {d : ℕ} (Q : Margin.Quote d) {m : ℕ} (hm : m < 3025) :
    eachWide Q m ≤ eachWide Q (m + 1) := by
  unfold eachWide
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : (15 : ℚ) * (max (m + 1) 253 : ℕ) ≤ 16 * (max m 253 : ℕ) := by
    exact_mod_cast (show 15 * max (m + 1) 253 ≤ 16 * max m 253 by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (fee_nonnegWide m)
  have h₃ := mul_le_mul_of_nonneg_right (growthWide hm) (by positivity : (0 : ℚ) ≤ (max m 253 : ℕ))
  linarith only [h₂, h₃]

theorem price_monoWide {d : ℕ} (Q : Margin.Quote d) {l m : ℕ} (hl : l ≤ m) (hm : m ≤ 3025) :
    eachWide Q l ≤ eachWide Q m := by
  induction m, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (successorWide Q (by omega))

section TableWide
variable {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n + 1)
local notation "F" => fun d l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os

theorem length_costWide {d : ℕ} (Q : Margin.Quote d) (hd : 55 ≤ d) {m : ℕ}
    (hs : os.length ≤ m) (hm : m ≤ 3025) :
    F d os ≤ (costWide Q m : ℝ) := by
  rw [amountWide, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  by_cases hlow : m ≤ 2921
  · have hi : (3367 - m) % 8 < 8 := Nat.mod_lt _ (by decide)
    have he : 35 ≤ (3367 - m) / 8 := by omega
    have hh : os.length + (3367 - m) % 8 + 8 * ((3367 - m) / 8) ≤ 3367 := by omega
    have hc := geometric8 bits t d rows os (Charge.quote Q hd) hi he (by omega) hh (min_le_min_right 253 hs)
    refine hc.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
      (Rat.cast_nonneg.mpr (Charge.nonnegative Q))) ?_)
    simp only [surchargeWide, hlow, ↓reduceIte, Rooted.extra, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    exact le_rfl
  · have hi : (3200 - m) % 5 < 5 := Nat.mod_lt _ (by decide)
    have he : 35 ≤ (3200 - m) / 5 := by omega
    have he55 : (3200 - m) / 5 ≤ 55 := by omega
    have hh : os.length + (3200 - m) % 5 + 5 * ((3200 - m) / 5) ≤ 3200 := by omega
    have hc := geometric5 bits t d rows os (Charge.quote Q hd) hi he he55 hh (min_le_min_right 253 hs)
    refine hc.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
      (Rat.cast_nonneg.mpr (Charge.nonnegative Q))) ?_)
    simp only [surchargeWide, hlow, ↓reduceIte, Rooted.extra, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    exact le_rfl

theorem distinctWide {d : ℕ} (Q : Margin.Quote d) (hd : 55 ≤ d) {m : ℕ}
    (hs : (D).length ≤ m) (hm : m ≤ 3025) :
    F d os ≤ (costWide Q m : ℝ) :=
  (measureReal_mono (Profile.compact bits t (by omega : 42 ≤ d) os)).trans
    (length_costWide bits t rows _ Q hd hs hm)

theorem per {d : ℕ} (Q : Margin.Quote d) (hd : 55 ≤ d) {m : ℕ}
    (hs : (D).length ≤ m) (hm : m ≤ 3025) (hb : eachWide Q m ≤ 1 / 2 ^ 40) :
    F d os ≤ (D).length * (1 / 2 ^ 40) := by
  have hh := (price_monoWide Q hs hm).trans hb
  have hr := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hr
  refine (distinctWide bits t rows os Q hd le_rfl (hs.trans hm)).trans ?_
  rw [costWide, Rat.cast_mul, Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem per82 (h : (D).length ≤ 3000) :
    F 82 os ≤ (D).length * (1 / 2 ^ 40) :=
  per bits t rows os Compensated.at82 (by decide) h (by decide) (by decide +kernel)

theorem per84 (h : (D).length ≤ 3000) :
    F 84 os ≤ (D).length * (1 / 2 ^ 40) :=
  per bits t rows os Compensated.at84 (by decide) h (by decide) (by decide +kernel)

theorem per85 (h : (D).length ≤ 2997) :
    F 85 os ≤ (D).length * (1 / 2 ^ 40) :=
  per bits t rows os Compensated.at85 (by decide) h (by decide) (by decide +kernel)

theorem per86 (h : (D).length ≤ 2985) :
    F 86 os ≤ (D).length * (1 / 2 ^ 40) :=
  per bits t rows os Compensated.at86 (by decide) h (by decide) (by decide +kernel)

theorem joint77 (h : (D).length ≤ 2941) :
    F 77 os ≤ 1 / 2 ^ 40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show costWide Compensated.at77 2941 ≤ 1 / 2 ^ 40 by decide +kernel)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hr
  exact (distinctWide bits t rows os Compensated.at77 (by decide) h (by decide)).trans hr

theorem joint78 (h : (D).length ≤ 2938) :
    F 78 os ≤ 1 / 2 ^ 40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show costWide Compensated.at78 2938 ≤ 1 / 2 ^ 40 by decide +kernel)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hr
  exact (distinctWide bits t rows os Compensated.at78 (by decide) h (by decide)).trans hr

/-- Simultaneous failure event on all NAND outputs up to `3,000` distinct gates
at every requested radius down to denominator `42`. -/
theorem arbitrary {d : ℕ} (hl : 42 ≤ d) (hh : d ≤ 84) (h : (D).length ≤ 3000) :
    F d os ≤ (D).length * (1 / 2 ^ 40) :=
  (measureReal_mono (Margin.shrink bits t hl hh os)).trans (per84 bits t rows os h)

/-- Single `2^-40` joint failure budget for arbitrary-wiring circuits up to `2,941` distinct gates
at every requested radius `42 ≤ d ≤ 77`. -/
theorem joint {d : ℕ} (hl : 42 ≤ d) (hh : d ≤ 77) (h : (D).length ≤ 2941) :
    F d os ≤ 1 / 2 ^ 40 :=
  (measureReal_mono (Margin.shrink bits t hl hh os)).trans (joint77 bits t rows os h)

end TableWide

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
