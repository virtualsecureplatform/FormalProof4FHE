import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAdaptRisk

/-! # Selecting a useful pair from the expected count of accepted answers -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Active" => {j : Edge k // live k l j}
local notation "Perm" => Equiv.Perm (Fin (dimension l))


theorem pick {I : Type} [Fintype I] [Nonempty I] (a b : ℕ) (hc : Fintype.card I ≤ b)
    (u v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hg : 1 ≤ (a:ℝ) * ∑ i, (u i - v i)) :
    ∃ i, 1 ≤ ((↑(a*b) : ℝ) * u i) ∧ v i ≤ u i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ u i - v i) Finset.univ_nonempty
  have ht : (∑ t, (u t - v t)) ≤ (Fintype.card I:ℝ)*(u i - v i) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hi
  have hr : 1 ≤ (a:ℝ) * ((Fintype.card I:ℝ)*(u i - v i)) :=
    hg.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hh : 0 ≤ u i - v i := by
    by_contra! hn
    exact (not_le_of_gt zero_lt_one) (hr.trans (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn.le)))
  refine ⟨i,hr.trans ?_,sub_nonneg.mp hh⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hc)
    (sub_le_self _ (hv i)) hh (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem exact_nonnegative (h : Room) (j : Edge k) (f : Trial k l) :
    0 ≤ exactRisk k h j f := by
  unfold exactRisk
  apply Finset.le_expect Finset.univ_nonempty
  intro s _
  apply Finset.le_expect Finset.univ_nonempty
  intro A _
  unfold flag
  split <;> norm_num

theorem mistake_nonnegative (ρ : Flood) (h : Room) (j : Edge k) (f : Trial k l) :
    0 ≤ mistake k ρ h j f := by
  unfold mistake rate
  apply Finset.le_expect Finset.univ_nonempty
  intro s _
  apply Finset.le_expect Finset.univ_nonempty
  intro A _
  unfold expectation
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg ENNReal.toReal_nonneg
  simp only [flag]
  split <;> norm_num

theorem per_pair {d x y : ℝ} (hd : 0 < d) (ht : d*(8*(n:ℝ)^2)*y ≤ x) :
    y ≤ x*quota l/d := by
  have hn : 0 < n := by rw [dim_formula]; positivity
  rw [quota,le_div_iff₀ hd,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [ht]

end Mini.Remix.Roll.Wet.Public.Rounded.Adaptive

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
