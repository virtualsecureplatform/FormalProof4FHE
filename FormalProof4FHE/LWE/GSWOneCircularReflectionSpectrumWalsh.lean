import FormalProof4FHE.LWE.GSWOneCircularEdgeReflectionSecurity

/-! # Selecting Walsh coefficients of the reflection comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ReflectionSpectrum
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

open HintFeatures (transform)

section
variable {m : ℕ}
local notation "Key" => Bits m
local notation "Id" => (fun _ : Fin m ↦ false)

noncomputable def coef (f : Key → ℝ) (r : Key) := 𝔼 x, (Parity.walsh r x : ℝ) * f x

noncomputable def kernel (S : Finset (Key)) := transform
  (fun r ↦ if r ∈ S then (1 : ℝ) else 0)

theorem mass (S : Finset (Key)) : (𝔼 x, kernel S x ^ 2) = (S.card : ℝ) := by
  rw [kernel,HintFeatures.energy]
  simp

theorem value (S : Finset (Key)) (x : Key) :
    kernel S x = ∑ r ∈ S, (Parity.walsh r x : ℝ) := by
  simp only [kernel,transform,mul_ite,mul_zero,mul_one,← Finset.sum_filter]
  simp [NativeSpan.walsh_swap x]

theorem extract (S : Finset (Key)) (f : Key → ℝ) :
    (𝔼 x, kernel S x * f x) = ∑ r ∈ S, coef f r := by
  simp only [coef,value,Finset.sum_mul,Finset.expect_sum_comm]

theorem recover (f : Key → ℝ) : f Id = ∑ r, coef f r := by
  rw [HintFeatures.expansion f Id]
  simp [Parity.walsh,Parity.bitSign,coef,Fintype.expect_eq_sum_div_card,
    transform,← Finset.sum_div]

theorem subtract (S : Finset (Key)) (f : Key → ℝ) :
    f Id - (𝔼 x, kernel S x * f x) = ∑ r ∈ Sᶜ, coef f r := by
  rw [extract,recover f,sub_eq_iff_eq_add',Finset.sum_add_sum_compl]

end

end FormalProof4FHE.LWE.GSWOneCircular.ReflectionSpectrum
