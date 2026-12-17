import FormalProof4FHE.LWE.GSWOneCircularBodyPowerFamily
import FormalProof4FHE.LWE.GSWOneCircularTangentEnergy
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # Simultaneous control of all proper block supports

The test samples an erasure pattern and squares its signed distinguishing
gap using an independent experiment. Inclusion-exclusion is only used in
the analysis. -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Cover
open GSWSampling Interaction Extrapolate

variable {N : ℕ}

def code : Groups N ≃ (Fin N → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := Finset.univ.filter fun i ↦ b i = true
  left_inv S := by ext; simp
  right_inv b := by funext i; simp

section
variable {α : Type} (X Y : ProbComp α) (T : Groups N → α → ProbComp Bool)

def pool := Color.mix fun b ↦ Tangent.square X Y (T (code.symm b))

theorem pooled :
    (∑ S, (delta X Y (T S))^2) = (2:ℝ)^N * 2 * delta X Y (pool X Y T) := by
  rw [pool, Color.mix_delta]
  simp_rw [Tangent.square_delta]
  rw [Fintype.expect_eq_sum_div_card, ← Equiv.sum_comp code]
  simp only [Equiv.symm_apply_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_div]
  field_simp

theorem single (S : Groups N) :
    (delta X Y (T S))^2 ≤ (2:ℝ)^N * 2 * |delta X Y (pool X Y T)| := by
  refine (Finset.single_le_sum (f := fun U ↦ (delta X Y (T U))^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ S)).trans ?_
  rw [pooled]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
end

variable {q n d l : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin N → Fin d ⊕ Fin l ≃ Fin n) (D : Observer g n p)
  (base : Sketch.Mask q n (errorCount g n p) → Sketch.Vec q (errorCount g n p))
  (χ : ProbComp (ZMod q))
local notation "M" => errorCount g n p
local notation "F" => profile g p D base χ
local notation "U" => touched g p E
local notation "L" => left g p E D base
local notation "R" => right g p E D base

def audit {m : ℕ} (T : Groups N → BatchTranscript (ZMod q) m M → ProbComp Bool) :=
  pool (LearningWithErrors.distr (binary m M χ))
    (LearningWithErrors.uniformDistr (binary m M χ)) T

noncomputable def expense :=
  LearningWithErrors.realAdvantage (binary d M χ) (audit (n := n) g p χ L) +
    LearningWithErrors.realAdvantage (binary n M χ) (audit (n := n) g p χ R)

noncomputable def kept (S : Groups N) := F (retain g p E Sᶜ)
local notation "K" => kept g p E D base χ

theorem pattern (S : Groups N) (hs : S ≠ Finset.univ) :
    |K S| ≤ Real.sqrt ((2:ℝ)^N * 4 * expense g p E D base χ) := by
  have hn : Sᶜ.Nonempty := by
    by_contra h
    exact hs (Finset.eq_univ_of_forall fun i ↦ by
      by_contra hi
      exact h ⟨i, Finset.mem_compl.mpr hi⟩)
  unfold kept
  rw [← branch g p E D base χ _ hn, expense, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage]
  have h (m : ℕ) (T : Groups N → BatchTranscript (ZMod q) m M → ProbComp Bool) :
      (diff (n := n) g p χ (T Sᶜ))^2 ≤ (2:ℝ)^N * 2 *
        |diff (n := n) g p χ (audit (n := n) g p χ T)| :=
    single _ _ T _
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  change _ ≤ (2:ℝ)^N * 4 * (|diff (n := n) g p χ (audit (n := n) g p χ L)| +
    |diff (n := n) g p χ (audit (n := n) g p χ R)|)
  nlinarith [h d L, h n R, sq_nonneg (diff (n := n) g p χ (L Sᶜ) + diff (n := n) g p χ (R Sᶜ))]

theorem support (S : Groups N) :
    coeff K S = ∑ A, if U A = S then coeff F A else 0 := by
  rw [← one_mul (coeff _ S)]
  apply Internal.Shuffle.unique _ (fun V ↦ ∑ A, if U A = V then coeff F A else 0)
  intro V
  simp only [one_mul, Finset.sum_mul]
  rw [Finset.sum_comm, kept, Interaction.expand F (retain g p E Vᶜ)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [separate, Sides.avoid]

theorem proper (S : Groups N) (hs : S ≠ Finset.univ) :
    |coeff K S| ≤ (2:ℝ)^N * Real.sqrt ((2:ℝ)^N * 4 * expense g p E D base χ) := by
  rw [Internal.Shuffle.inversion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := S.powerset) (g := fun _ ↦ Real.sqrt
    ((2:ℝ)^N * 4 * expense g p E D base χ)) (fun W _ ↦ ?_)).trans ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact pattern g p E D base χ _ fun he ↦ hs (Finset.eq_univ_of_forall fun i ↦
      Finset.sdiff_subset (he.symm ▸ Finset.mem_univ i))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (by simpa using Finset.card_le_univ S)) (Real.sqrt_nonneg _)


noncomputable def allowance :=
  ((2:ℝ)^N)^2 * Real.sqrt ((2:ℝ)^N * 4 * expense g p E D base χ)

theorem proper_sum (w : Groups N → ℝ) (hw : ∀ S, |w S| ≤ 1) (hz : w Finset.univ = 0) :
    |∑ A, coeff F A * w (U A)| ≤ allowance g p E D base χ := by
  have he : (∑ A, coeff F A * w (U A)) = ∑ S, coeff K S * w S := by
    simp_rw [support, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun S A ↦ (if U A = S then coeff F A else 0) * w S)]
    simp
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ (2:ℝ)^N * Real.sqrt
    ((2:ℝ)^N * 4 * expense g p E D base χ)) (fun S _ ↦ ?_)).trans ?_
  · by_cases hs : S = Finset.univ
    · rw [hs, hz, mul_zero, abs_zero]
      positivity
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw S)).trans (proper g p E D base χ S hs)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, allowance, sq, mul_assoc ((2:ℝ)^N) ((2:ℝ)^N)]

noncomputable def high (h : ℕ) (w : Groups N → ℝ) :=
  ∑ A ∈ Finset.univ \ Internal.Shuffle.small M h, coeff F A * w (U A)

theorem high_bound (h : ℕ) (w : Groups N → ℝ) (hw : ∀ S, |w S| ≤ 1) (hz : w Finset.univ = 0) :
    |high g p E D base χ h w| ≤ allowance g p E D base χ +
      ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
  have he := proper_sum g p E D base χ w hw hz
  rw [← Finset.sum_sdiff (Finset.subset_univ (Internal.Shuffle.small M h))] at he
  unfold high
  have hu : |∑ A ∈ Internal.Shuffle.small M h, coeff F A * w (U A)| ≤
      ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw _)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hu).1, (abs_le.mp hu).2]

noncomputable def all (h : ℕ) :=
  ∑ A ∈ (Finset.univ \ Internal.Shuffle.small M h).filter (fun A ↦ U A = Finset.univ),
    coeff F A

theorem comparison (h : ℕ) :
    |advantage g n p χ D - abs (all g p E D base χ h)| ≤ allowance g p E D base χ +
      ∑ A ∈ Internal.Shuffle.small M h, |coeff F A| := by
  let w : Groups N → ℝ := fun S ↦ if S = Finset.univ then 0 else 1
  have he := proper_sum g p E D base χ w (by intro S; unfold w; split <;> simp) (by simp [w])
  rw [full g p D base χ]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have hid : F Finset.univ - all g p E D base χ h =
      (∑ A, coeff F A * w (U A)) +
      ∑ A ∈ Internal.Shuffle.small M h, if U A = Finset.univ then coeff F A else 0 := by
    rw [Interaction.expand F Finset.univ, all, Finset.sum_filter, sub_eq_iff_eq_add]
    rw [add_assoc, add_comm (∑ A ∈ Internal.Shuffle.small M h, _),
      Finset.sum_sdiff (Finset.subset_univ (Internal.Shuffle.small M h)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [w, monomialAt]
    split <;> simp
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
  split <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.BodyGrid.Cover
