import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeLine

/-! # Amplifying the chance of two answers at each scale -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


open Correction.Affine.Digits.BinaryTemplates (product)

theorem union_bound {I X : Type} [Fintype I] [Fintype X]
    (P : I → X → Prop) {b : ℝ} (hb : ∀ i, (𝔼 x, flag (P i x)) ≤ b) :
    (𝔼 x, flag (∃ i, P i x)) ≤ (Fintype.card I:ℝ)*b := by
  have ht (x) : flag (∃ i, P i x) ≤ ∑ i, flag (P i x) := by
    have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ flag (P i x) := by
      unfold flag
      split <;> norm_num
    by_cases he : ∃ i, P i x
    · rw [flag,ite_eq_left he]
      obtain ⟨i,hi⟩ := he
      have hh := Finset.single_le_sum hn (Finset.mem_univ i)
      rw [show flag (P i x) = 1 by simp [flag,hi]] at hh
      exact hh
    rw [flag,ite_eq_right he]
    exact Finset.sum_nonneg hn
  refine (Finset.expect_le_expect (fun x _ ↦ ht x)).trans ?_
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)

theorem repeated (P : T → Prop) (t m q : ℕ) (hp : 2 ≤ (m:ℝ)*(𝔼 a, flag (P a))) :
    (𝔼 X : Fin (m*q) → T, flag (∀ i, ¬hit k t m P (X i))) ≤ (1/2:ℝ)^q := by
  let H := hit k t m P
  have ht (X : Fin (m*q) → T) : flag (∀ i, ¬H (X i)) = ∏ i, (1 - flag (H (X i))) := by
    by_cases hx : ∀ i, ¬H (X i)
    · simp [flag,hx]
    rw [flag,ite_eq_right hx]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [flag,hi])).symm
  have hn : 0 ≤ 𝔼 a, flag (H a) := by
    apply Finset.le_expect Finset.univ_nonempty
    intro a _
    unfold flag
    split <;> norm_num
  have hu : (𝔼 a, flag (H a)) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro a _
    unfold flag
    split <;> norm_num
  have hh : 1 ≤ (m:ℝ)*(𝔼 a, flag (H a)) := by
    unfold H
    linarith only [hp,hit_bound k P t m]
  change (𝔼 X : Fin (m*q) → T, flag (∀ i, ¬H (X i))) ≤ _
  simp_rw [ht]
  rw [product (fun _ : Fin (m*q) ↦ fun a ↦ 1 - flag (H a))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hu) _) (ProbeSpan.miss_decay hn hu m hh) _

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
