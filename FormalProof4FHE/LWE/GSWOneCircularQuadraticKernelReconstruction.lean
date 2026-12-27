import FormalProof4FHE.LWE.GSWOneCircularQuadraticRankRecover

/-! # Signed reconstruction and coset centering -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticKernel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered origin energy)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable {I G : Type} [Fintype I] [Fintype G]

theorem cauchy (f g : I → G → ℝ) :
    |𝔼 i, 𝔼 w, f i w * g i w|^2 ≤ (𝔼 i, 𝔼 w, (f i w)^2) * 𝔼 i, 𝔼 w, (g i w)^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : I × G ↦ f p.1 p.2) (fun p ↦ g p.1 p.2)
  rw [sq_abs]
  simpa only [← Finset.univ_product_univ,Finset.expect_product] using h

end

section

variable {G : Type} [Fintype G] [AddCommGroup G]

noncomputable def mix (p f : G → ℝ) (t : G) := 𝔼 w, p w * f (t+w)

theorem commutes (p f : G → ℝ) : centered (mix p f) 0 = 𝔼 w, p w * centered f w := by
  simp only [centered,mix,zero_add,mul_sub,Finset.expect_sub_distrib,Finset.mul_expect]
  congr 1
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun w _ ↦ Finset.expect_congr rfl fun t _ ↦ by rw [add_comm (t+t)]

theorem centered_error (p f : G → ℝ) {δ : ℝ} (h : ∀ t, |f t - mix p f t| ≤ δ) :
    |centered f 0 - 𝔼 w, p w * centered f w| ≤ δ+δ := by
  rw [← commutes,centered,centered,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h 0) (uniform_average _ _ (fun t ↦ h _)))

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticKernel
