module
public import FormalProof4FHE.TFHE.PBSOrderMixWeighted
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.BlockCDF
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
set_option exponentiation.threshold 250000
set_option maxRecDepth 20000

section DirectL1TwoWeights

/-- Direct-L1 `TwoWeights` comparison with ZERO `Greedy.gaps` and ZERO gate-count cap:
if every transcript satisfying `P` has `TwoWeights.price w (residual (R y)) ≤ T`,
then the real-vs-fresh probability gap on `P` is at most `630 * (T * (1 + w)^n)`. -/
theorem direct_compare (w : TwoWeights.Weight) {n : ℕ}
    (s : Setup stock) (x : Errors stock)
    (R : Log n ColumnLaw.Cell → Fin n → Cipher)
    (P : Log n ColumnLaw.Cell → Prop) (h : Prior R)
    {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ y, P y → TwoWeights.price w (Harmonic.residual (Harmonic.requests (R y))) ≤ T) :
    |(𝔼 W, flag (P (ColumnLaw.rotation s x R W))) -
      (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z)))| ≤
      630 * (T * (1 + w.val) ^ n) := by
  let A : (Fin n → Cipher) → Finset (Tuple n) := fun cs => Harmonic.residual (Harmonic.requests cs)
  have hsub : ∀ cs, A cs ⊆ Harmonic.residual (Harmonic.requests cs) := fun _ => Finset.Subset.refl _
  have hid := Quarter.identity s x R P A h hsub
  have hrem_empty : ∀ cs, Quarter.remainder A cs = ∅ := by
    intro cs
    ext q
    simp [Quarter.remainder, A]
  have hrem_zero : Quarter.signed s x R P (Quarter.remainder A) = 0 := by
    unfold Quarter.signed Quarter.column Quarter.amount
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hrem_empty, Finset.sum_empty, Finset.sum_const_zero, Complex.zero_re,
      Fintype.expect_const]
  rw [hid, hrem_zero, add_zero]
  exact TwoWeights.signed_le w s x R P A h hT hb

/-- Pointwise Direct-L1 Markov inequality on `TwoWeights.price w (residual (J u))`:
eliminates `Greedy.gaps` and `OrderBand.share` completely. -/
theorem direct_markov (w : TwoWeights.Weight) {n : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (J : α → Fin n → Cipher) {T : ℝ} (hT : 0 < T) :
    (𝔼 u, flag (T < TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u))))) ≤
      (1 / T) * ∑ q : Tuple n,
        (𝔼 u, flag (q ∈ Harmonic.residual (Harmonic.requests (J u)))) *
          (TwoWeights.scale w q)⁻¹ := by
  have hpt (u : α) :
      flag (T < TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u)))) * T ≤
        TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u))) := by
    by_cases h : T < TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u)))
    · rw [flag_true h, one_mul]
      exact h.le
    rw [flag_false h, zero_mul]
    exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (TwoWeights.scale_pos w _).le
  have hexp :
      (𝔼 u, flag (T < TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u))))) * T ≤
        𝔼 u, TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u))) := by
    rw [mul_comm, Finset.mul_expect]
    exact Finset.expect_le_expect fun u _ => by rw [mul_comm]; exact hpt u
  have hrew :
      (𝔼 u, TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u)))) =
        ∑ q : Tuple n,
          (𝔼 u, flag (q ∈ Harmonic.residual (Harmonic.requests (J u)))) *
            (TwoWeights.scale w q)⁻¹ := by
    have hsum (u : α) :
        TwoWeights.price w (Harmonic.residual (Harmonic.requests (J u))) =
          ∑ q : Tuple n, flag (q ∈ Harmonic.residual (Harmonic.requests (J u))) *
            (TwoWeights.scale w q)⁻¹ := by
      unfold TwoWeights.price
      rw [← Finset.sum_subset (Finset.subset_univ (Harmonic.residual (Harmonic.requests (J u))))]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [flag_true hq, one_mul]
      · intro q _ hq
        rw [flag_false hq, zero_mul]
    simp_rw [hsum, Finset.expect_sum_comm, ← Finset.expect_mul]
  rw [hrew] at hexp
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hT]
  exact hexp

end DirectL1TwoWeights

section MinCDF

/-- Elementary pointwise finite-grid CDF upper bound for a value in `[0, t m]`. -/
theorem grid_cdf_point {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0)
    (hmono : ∀ j : Fin m, t j.castSucc ≤ t j.succ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ t (Fin.last m)) :
    x ≤ ∑ j : Fin m, t j.succ * flag (t j.castSucc < x) := by
  by_cases hz : x = 0
  · subst hz
    refine Finset.sum_nonneg fun j _ => ?_
    have hj0 : 0 ≤ t j.succ := by
      have h0j : t 0 ≤ t j.succ := by
        have hstep : ∀ k (hk : k ≤ m), t 0 ≤ t ⟨k, Nat.lt_succ_of_le hk⟩ := by
          intro k hk
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            exact (ih (Nat.le_of_succ_le hk)).trans (hmono ⟨k, hk⟩)
        exact hstep j.succ.val (Nat.le_of_lt_succ j.succ.isLt)
      linarith only [ht0, h0j]
    exact mul_nonneg hj0 (flag_nonneg _)
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hz)
  have hex : ∃ j : Fin m, t j.castSucc < x ∧ x ≤ t j.succ := by
    have hind : ∀ k (hk : k ≤ m), x ≤ t ⟨k, Nat.lt_succ_of_le hk⟩ →
        ∃ j : Fin m, j.val < k ∧ t j.castSucc < x ∧ x ≤ t j.succ := by
      intro k hk hxk
      induction k with
      | zero =>
        change x ≤ t 0 at hxk
        linarith only [ht0, hxpos, hxk]
      | succ k ih =>
        by_cases hlt : t ⟨k, by omega⟩ < x
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlt, hxk⟩
        obtain ⟨j, hjlt, h1, h2⟩ := ih (Nat.le_of_succ_le hk) (not_lt.mp hlt)
        exact ⟨j, Nat.lt_succ_of_lt hjlt, h1, h2⟩
    obtain ⟨j, _, h1, h2⟩ := hind m le_rfl hxm
    exact ⟨j, h1, h2⟩
  obtain ⟨j₀, hj1, hj2⟩ := hex
  have hnonneg : ∀ j : Fin m, 0 ≤ t j.succ * flag (t j.castSucc < x) := by
    intro j
    have hstep : ∀ k (hk : k ≤ m), t 0 ≤ t ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono ⟨k, hk⟩)
    have h0j : 0 ≤ t j.succ := by
      have := hstep j.succ.val (Nat.le_of_lt_succ j.succ.isLt)
      linarith only [ht0, this]
    exact mul_nonneg h0j (flag_nonneg _)
  refine le_trans hj2 ?_
  calc
    t j₀.succ = t j₀.succ * flag (t j₀.castSucc < x) := by rw [flag_true hj1, mul_one]
    _ ≤ ∑ j : Fin m, t j.succ * flag (t j.castSucc < x) :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j₀)

/-- Exact `min`-CDF block reduction: for `K` independent blocks with nonnegative weight `w`
and per-block failure score `f : α → ℝ` in `[0, t m]`, the weighted sum of `min_b f(B b)`
factorizes cleanly through `K`-th powers of the single-block CDF, avoiding the chi-squared
small-norm tail blow-up of blockwise AM-GM. -/
theorem min_cdf_product {α : Type} [Fintype α] {K m : ℕ} (hK : 0 < K)
    (t : Fin (m + 1) → ℝ) (ht0 : t 0 = 0)
    (hmono : ∀ j : Fin m, t j.castSucc ≤ t j.succ)
    (f w : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfm : ∀ x, f x ≤ t (Fin.last m))
    (hw0 : ∀ x, 0 ≤ w x) :
    (∑ B : Fin K → α,
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun b => f (B b))) *
          ∏ b : Fin K, w (B b)) ≤
      ∑ j : Fin m, t j.succ * (∑ x : α, flag (t j.castSucc < f x) * w x) ^ K := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  have hpt (B : Fin K → α) :
      Finset.univ.inf' hne (fun b => f (B b)) ≤
        ∑ j : Fin m, t j.succ * ∏ b : Fin K, flag (t j.castSucc < f (B b)) := by
    have hinf0 : 0 ≤ Finset.univ.inf' hne (fun b => f (B b)) :=
      Finset.le_inf' hne _ fun b _ => hf0 (B b)
    have hinfm : Finset.univ.inf' hne (fun b => f (B b)) ≤ t (Fin.last m) :=
      (Finset.inf'_le _ (Finset.mem_univ ⟨0, hK⟩)).trans (hfm (B ⟨0, hK⟩))
    refine (grid_cdf_point t ht0 hmono hinf0 hinfm).trans (Finset.sum_le_sum fun j _ => ?_)
    apply mul_le_mul_of_nonneg_left _ ?_
    · by_cases hlt : t j.castSucc < Finset.univ.inf' hne (fun b => f (B b))
      · rw [flag_true hlt]
        have hall : ∀ b : Fin K, t j.castSucc < f (B b) := fun b =>
          lt_of_lt_of_le hlt (Finset.inf'_le _ (Finset.mem_univ b))
        have hprod : (∏ b : Fin K, flag (t j.castSucc < f (B b))) = 1 :=
          Finset.prod_eq_one fun b _ => flag_true (hall b)
        rw [hprod]
      · rw [flag_false hlt]
        exact Finset.prod_nonneg fun b _ => flag_nonneg _
    · have hstep : ∀ k (hk : k ≤ m), t 0 ≤ t ⟨k, Nat.lt_succ_of_le hk⟩ := by
        intro k hk
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono ⟨k, hk⟩)
      have := hstep j.succ.val (Nat.le_of_lt_succ j.succ.isLt)
      linarith only [ht0, this]
  refine (Finset.sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_right (hpt B) (Finset.prod_nonneg fun b _ => hw0 (B b))).trans ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hfac :
      (∑ B : Fin K → α, (∏ b : Fin K, flag (t j.castSucc < f (B b))) * ∏ b : Fin K, w (B b)) =
        (∑ x : α, flag (t j.castSucc < f x) * w x) ^ K := by
    simp_rw [← Finset.prod_mul_distrib]
    have hps := (Fintype.prod_sum (fun (_ : Fin K) (x : α) =>
      flag (t j.castSucc < f x) * w x)).symm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
    exact hps
  rw [hfac]

end MinCDF

section FourierCharacter

/-- 2D characteristic function of TFHEpp's 4-letter subset-switch step
`{(0, v), (v, 0), (0, 0), (-v, 0)}` at angles `(α, β) = (2π v ξ₁ / Q, 2π v ξ₂ / Q)`. -/
def letterChar (α β : ℝ) : ℂ :=
  Complex.ofReal ((1 + Real.cos β + 2 * Real.cos α) / 4) +
    Complex.ofReal (Real.sin β / 4) * Complex.I

/-- Exact polynomial formula for the squared modulus of `letterChar α β` in terms of
`x = sin²(α/2)` and `y = sin²(β/2)`:
`‖letterChar α β‖² = (1 - x)² + y * (x - 3/4)`. -/
theorem letterChar_norm_sq (α β : ℝ) :
    ‖letterChar α β‖ ^ 2 =
      (1 - Real.sin (α / 2) ^ 2) ^ 2 +
        Real.sin (β / 2) ^ 2 * (Real.sin (α / 2) ^ 2 - 3 / 4) := by
  have hre : (letterChar α β).re = (1 + Real.cos β + 2 * Real.cos α) / 4 := by
    simp only [letterChar, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have him : (letterChar α β).im = Real.sin β / 4 := by
    simp only [letterChar, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hca : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul' (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hcb : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    have := Real.cos_two_mul' (β / 2)
    rw [show 2 * (β / 2) = β by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (β / 2)
    linarith
  have hsb : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by
    have := Real.sin_sq_add_cos_sq β
    linarith
  rw [hca]
  have h1 : ((1 + Real.cos β + 2 * (1 - 2 * Real.sin (α / 2) ^ 2)) / 4) *
      ((1 + Real.cos β + 2 * (1 - 2 * Real.sin (α / 2) ^ 2)) / 4) +
      (Real.sin β / 4) * (Real.sin β / 4) =
      ((1 + Real.cos β + 2 * (1 - 2 * Real.sin (α / 2) ^ 2)) ^ 2 + Real.sin β ^ 2) / 16 := by ring
  rw [h1, hsb, hcb]
  ring

end FourierCharacter

section DirectL1QuarterMix

/-- Unit-weight `TwoWeights` parameter `w = 1`, giving `eff(k) = 2 / max 1 (16 ‖χ k - 1‖)`
with L1 sum `≤ (11/52) * 2^d` on every subgroup `C_{2^d}` (`7 ≤ d ≤ 16`). -/
def unitWeight : TwoWeights.Weight := ⟨1, by norm_num⟩

def rational1 (a : Z) : ℚ := max 1 (32 * (Arc.angle a - (Arc.angle a) ^ 3 / 6))
def eff1 (a : Z) : ℝ := 2 * (TwoWeights.gain unitWeight a)⁻¹
def cost1 (a : Z) : ℚ := 2 * (rational1 a)⁻¹

theorem rational1_le (a : Z) : (rational1 a : ℝ) ≤ TwoWeights.gain unitWeight a := by
  rw [rational1, Rat.cast_max, Rat.cast_one]
  refine max_le (TwoWeights.lower unitWeight _) (le_trans ?_ (le_max_right _ _))
  change _ ≤ 1 - (1 : ℝ) + 16 * (1 : ℝ) * ‖chi a - 1‖
  push_cast
  linarith only [Arc.chord a, Arc.sine a]

theorem eff1_le (a : Z) : eff1 a ≤ (cost1 a : ℝ) := by
  have he : (1 : ℝ) ≤ (rational1 a : ℝ) := by exact_mod_cast (le_max_left (1 : ℚ) _)
  have hinv := inv_le_inv₀ (TwoWeights.gain_pos unitWeight a) (lt_of_lt_of_le zero_lt_one he)
    |>.mpr (rational1_le a)
  unfold eff1 cost1
  push_cast
  linarith only [hinv]

theorem eff1_mono (a b : Z) (h : Arc.radius b ≤ Arc.radius a) :
    eff1 a ≤ (cost1 b : ℝ) := by
  have he : (1 : ℝ) ≤ (rational1 b : ℝ) := by exact_mod_cast (le_max_left (1 : ℚ) _)
  have hu : (rational1 b : ℝ) ≤ TwoWeights.gain unitWeight a := by
    rw [rational1, Rat.cast_max, Rat.cast_one]
    refine max_le (TwoWeights.lower unitWeight _) (le_trans ?_ (le_max_right _ _))
    have hs : Real.sin (Real.pi * Arc.radius b / 65536) ≤
        Real.sin (Real.pi * Arc.radius a / 65536) := by
      have ha : (Arc.radius a : ℝ) ≤ 32768 := by
        exact_mod_cast (show Arc.radius a ≤ 32768 by unfold Arc.radius; omega)
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · exact le_trans (by linarith only [Real.pi_pos]) (by positivity : (0 : ℝ) ≤ _)
      · linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
      gcongr
    change _ ≤ 1 - (1 : ℝ) + 16 * (1 : ℝ) * ‖chi a - 1‖
    push_cast
    linarith only [Arc.chord a, hs, Arc.sine b]
  have hinv := inv_le_inv₀ (TwoWeights.gain_pos unitWeight a) (lt_of_lt_of_le zero_lt_one he)
    |>.mpr hu
  unfold eff1 cost1
  push_cast
  linarith only [hinv]

set_option maxHeartbeats 24000000 in
theorem coarse1 : ∑ b : OrderBand.Bin, cost1 (OrderBand.low b) ≤ (11 / 52 : ℚ) * 512 := by
  decide +kernel

set_option maxHeartbeats 14000000 in
theorem short1 :
    ∀ i : Fin 2,
      ∑ b : Fin (2 ^ (7 + i.val)), cost1 (OrderBand.point (7 + i.val) b) ≤
        (11 / 52 : ℚ) * 2 ^ (7 + i.val) := by
  decide +kernel

theorem total1 {d : ℕ} (hd : 7 ≤ d) (hi : d ≤ 16) :
    ∑ b : Fin (2 ^ d), eff1 (OrderBand.point d b) ≤ (11 / 52 : ℝ) * 2 ^ d := by
  rcases lt_or_ge d 9 with h | h
  · have hu : ∑ b : Fin (2 ^ d), cost1 (OrderBand.point d b) ≤ (11 / 52 : ℚ) * 2 ^ d := by
      interval_cases d
      · exact short1 0
      · exact short1 1
    refine (Finset.sum_le_sum fun b _ => eff1_le (OrderBand.point d b)).trans ?_
    rw [← Rat.cast_sum]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hu
  have hc : (∑ b : OrderBand.Bin, (cost1 (OrderBand.low b) : ℝ)) ≤ (11 / 52 : ℝ) * 512 := by
    rw [← Rat.cast_sum]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr coarse1
  rw [← Equiv.sum_comp (OrderBand.split h) (fun i => eff1 (OrderBand.point d i)),
    Fintype.sum_prod_type]
  refine le_trans (b := ∑ b : OrderBand.Bin, ∑ _ : Fin (2 ^ (d - 9)),
      (cost1 (OrderBand.low b) : ℝ))
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ =>
      eff1_mono _ _ (OrderBand.lower hi h b x)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ (d - 9))).trans_eq ?_
  rw [mul_comm, mul_assoc, show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_add, Nat.add_sub_of_le h]

/-- Total Direct-L1 weight of the entire subgroup `C_{2^d}^G` under `unitWeight`:
`(1 + 1)^G * ∑_{q ∈ C_{2^d}^G} (scale unitWeight q)⁻¹ ≤ ((11/52) * 2^d)^G`. -/
theorem subgroup_l1_weight {G d : ℕ} (hd : 7 ≤ d) (hi : d ≤ 16) :
    (2 : ℝ) ^ G * (∑ b : Fin G → Fin (2 ^ d),
        (TwoWeights.scale unitWeight (OrderBand.spell d b))⁻¹) ≤
      ((11 / 52 : ℝ) * 2 ^ d) ^ G := by
  have hprod :
      (2 : ℝ) ^ G * (∑ b : Fin G → Fin (2 ^ d),
          (TwoWeights.scale unitWeight (OrderBand.spell d b))⁻¹) =
        (∑ i : Fin (2 ^ d), eff1 (OrderBand.point d i)) ^ G := by
    rw [Finset.mul_sum]
    have hps := Fintype.prod_sum (fun (_ : Fin G) (i : Fin (2 ^ d)) =>
      eff1 (OrderBand.point d i))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
    rw [hps]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold eff1 TwoWeights.scale OrderBand.spell
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib]
    rfl
  rw [hprod]
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (inv_nonneg.mpr (TwoWeights.gain_pos unitWeight _).le))
    (total1 hd hi) G

/-- Unconditional Direct-L1 `QuarterMix` gate-count frontier for full-layer relations
(`orders19 q d = d`) across all `7 ≤ d ≤ 16`. Reaches `5,695` gates at `d = 16`
(breaking the `5,517` KSK-rank ceiling by `+178` gates and `QuarterMix.limit19 16 = 5,462`
by `+233` gates) and `7,147` gates at `d = 7`. -/
def limit19_L1 (d : ℕ) : ℕ :=
  match d with
  | 7 => 7147
  | 8 => 6793
  | 9 => 6481
  | 10 => 6306
  | 11 => 6122
  | 12 => 6018
  | 13 => 5896
  | 14 => 5829
  | 15 => 5741
  | _ => 5695

def fitsL1 (g d B : ℕ) : Bool :=
  decide ((11 * 2 ^ d : ℕ) ^ g * 2 ^ 110 ≤ 52 ^ g * 2 ^ B)

theorem frontier19_L1 :
    ∀ i : Fin 10,
      fitsL1 (limit19_L1 (7 + i.val)) (7 + i.val)
        (((7 + i.val) / 2) * 9812 + ((7 + i.val) % 2) * 4699) := by
  decide +kernel

theorem fitsL1_mono {g₁ g₂ d B : ℕ} (hd : 7 ≤ d) (hg : g₁ ≤ g₂)
    (h : fitsL1 g₂ d B = true) : fitsL1 g₁ d B = true := by
  have hle : (11 * 2 ^ d : ℕ) ^ g₂ * 2 ^ 110 ≤ 52 ^ g₂ * 2 ^ B := of_decide_eq_true h
  apply decide_eq_true
  have h52le : 52 ≤ 11 * 2 ^ d := by
    have h2 : 2 ^ 7 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  have hpow : 52 ^ (g₂ - g₁) ≤ (11 * 2 ^ d) ^ (g₂ - g₁) := Nat.pow_le_pow_left h52le _
  have hpos : 0 < 52 ^ (g₂ - g₁) := pow_pos (by decide) _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    (11 * 2 ^ d) ^ g₁ * 2 ^ 110 * 52 ^ (g₂ - g₁)
      ≤ (11 * 2 ^ d) ^ g₁ * 2 ^ 110 * (11 * 2 ^ d) ^ (g₂ - g₁) :=
        Nat.mul_le_mul_left _ hpow
    _ = (11 * 2 ^ d) ^ g₂ * 2 ^ 110 := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hg]
    _ ≤ 52 ^ g₂ * 2 ^ B := hle
    _ = 52 ^ g₁ * 2 ^ B * 52 ^ (g₂ - g₁) := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hg]

/-- Unconditional Direct-L1 elimination of ALL full-layer (`orders19 q d = d`) relations
on `C_{2^d}^G` for every `7 ≤ d ≤ 16` and every `G ≤ limit19_L1 d` (including `G = 5,695`
at full modulus `d = 16`), with total weighted probability `≤ 1 / 2^110` (ZERO `Greedy.gaps`
and ZERO open hypotheses). -/
theorem directL1_full19_eliminated (k : Response.Fixed) (t : Twiddles) (f : Hybrid.Registers)
    (bs : List Op) (h : OrderMixWeighted.coolTight (secret k.1) t k.2.2 k.2.1)
    (hb : ∀ o ∈ bs, o = ((0, 0) : Op))
    {d : ℕ} (hd : 7 ≤ d) (hi : d ≤ 16) (hg : bs.length ≤ limit19_L1 d) :
    (2 : ℝ) ^ bs.length *
      ∑ b : Fin bs.length → Fin (2 ^ d),
        flag ((QuarterMix.orders19 (OrderBand.spell d b) d).card = d) *
          (𝔼 u, flag (OrderBand.spell d b ∈
            Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) *
          (TwoWeights.scale unitWeight (OrderBand.spell d b))⁻¹ ≤ 1 / 2 ^ 110 := by
  let B := (d / 2) * 9812 + (d % 2) * 4699
  have hfit_lim : fitsL1 (limit19_L1 d) d B = true := by
    have hf := frontier19_L1 ⟨d - 7, by omega⟩
    simpa only [Nat.add_sub_of_le hd, B] using hf
  have hfit : fitsL1 bs.length d B = true := fitsL1_mono hd hg hfit_lim
  have hnat : (11 * 2 ^ d : ℕ) ^ bs.length * 2 ^ 110 ≤ 52 ^ bs.length * 2 ^ B :=
    of_decide_eq_true hfit
  have hterm (b : Fin bs.length → Fin (2 ^ d)) :
      flag ((QuarterMix.orders19 (OrderBand.spell d b) d).card = d) *
        (𝔼 u, flag (OrderBand.spell d b ∈
          Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) ≤
      1 / 2 ^ B := by
    by_cases hcard : (QuarterMix.orders19 (OrderBand.spell d b) d).card = d
    · rw [flag_true hcard, one_mul]
      have heq : QuarterMix.orders19 (OrderBand.spell d b) d = Finset.range d :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
      have hall : ∀ i < d, 19 ≤ (OrderMix.slice (List.ofFn (OrderBand.spell d b)).tail i).length := by
        intro i hi'
        have hm : i ∈ QuarterMix.orders19 (OrderBand.spell d b) d := by
          rw [heq]; exact Finset.mem_range.mpr hi'
        exact (Finset.mem_filter.mp hm).2
      have hfix := OrderMixWeighted.fixed_of_plan_tight k t f bs h hb (OrderBand.spell d b)
        (QuarterMix.rangePlan19 d) (QuarterMix.rangePlan19_nonempty (by omega))
        (QuarterMix.rangePlan19_valid d) (QuarterMix.rangePlan19_ready _ d hall)
      rwa [OrderMixWeighted.rangePlan19_bitsTight] at hfix
    · rw [flag_false hcard, zero_mul]
      positivity
  have hsum :
      (2 : ℝ) ^ bs.length *
        ∑ b : Fin bs.length → Fin (2 ^ d),
          flag ((QuarterMix.orders19 (OrderBand.spell d b) d).card = d) *
            (𝔼 u, flag (OrderBand.spell d b ∈
              Harmonic.residual (Harmonic.requests (Sparse.issued t k f bs u)))) *
            (TwoWeights.scale unitWeight (OrderBand.spell d b))⁻¹ ≤
      (1 / 2 ^ B : ℝ) *
        ((2 : ℝ) ^ bs.length * ∑ b : Fin bs.length → Fin (2 ^ d),
          (TwoWeights.scale unitWeight (OrderBand.spell d b))⁻¹) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_right (hterm b)
      (inv_nonneg.mpr (TwoWeights.scale_pos unitWeight _).le)
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_left (subgroup_l1_weight hd hi) (by positivity)).trans ?_
  have hreal : ((11 * 2 ^ d : ℝ) ^ bs.length) * (2 : ℝ) ^ 110 ≤
      (52 : ℝ) ^ bs.length * (2 : ℝ) ^ B := by exact_mod_cast hnat
  have hdiv : ((11 / 52 : ℝ) * 2 ^ d) ^ bs.length =
      (11 * 2 ^ d : ℝ) ^ bs.length / (52 : ℝ) ^ bs.length := by
    rw [show (11 / 52 : ℝ) * 2 ^ d = (11 * 2 ^ d : ℝ) / 52 by ring, div_pow]
  rw [hdiv, one_div, inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hreal

end DirectL1QuarterMix

end Circuit.BlockCDF
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
