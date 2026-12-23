import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationWiring

/-! # Joint covariance of fresh encryption for arbitrary secrets and messages -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)
variable (π ρ : Equiv.Perm (Fin (dimension k)))

local notation "Masks" => Matrix (Fin N) (Fin M) R
local notation "Err" => Fin M → R
open Tangent.Clique.Direct.Complement (mark)

def rearrange : Equiv.Perm (Masks) where
  toFun X i j := X (π i) (column k π ρ j)
  invFun X i j := X (π.symm i) (column k π.symm ρ.symm j)
  right_inv X := by ext i j; simp [column_inv]
  left_inv X := by
    ext i j
    simp only [Equiv.apply_symm_apply]
    exact congrArg (X i) (column_inv k π.symm ρ.symm j)

def rearrangeError : Equiv.Perm (Err) where
  toFun u j := u (column k π ρ j)
  invFun u j := u (column k π.symm ρ.symm j)
  right_inv u := by funext j; simp [column_inv]
  left_inv u := by funext j; exact congrArg u (column_inv k π.symm ρ.symm j)

theorem error_law :
    evalDist (rearrangeError k π ρ <$> ProbComp.sampleIID M (fresh k)) =
      evalDist (ProbComp.sampleIID M (fresh k)) := by
  apply evalDist_ext
  intro u
  rw [probOutput_map_equiv]
  simp only [ProbComp.sampleIID, FiniteProduct.probOutput_fin_mOfFn]
  exact Equiv.prod_comp (perm k π ρ).symm (fun j ↦ Pr[= u j | fresh k])

theorem body_law (s : Secret k) (X : Masks) (u : Err) :
    route k π ρ (X,binaryEmbed s ᵥ* X + u) =
      (rearrange k π ρ X,binaryEmbed (s ∘ π) ᵥ* rearrange k π ρ X + rearrangeError k π ρ u) := by
  refine Prod.ext rfl ?_
  funext j
  change (binaryEmbed s ᵥ* X) (column k π ρ j) + u (column k π ρ j) =
    (binaryEmbed (s ∘ π) ᵥ* rearrange k π ρ X) j + u (column k π ρ j)
  apply congrArg (· + _)
  unfold vecMul dotProduct
  exact (Equiv.sum_comp π (fun i ↦ binaryEmbed s i * X i (column k π ρ j))).symm

theorem law (s t : Secret k) (D : ViewObserver k) :
    observe k (D ∘ rewire k π ρ) s t = observe k D (s ∘ π) (t ∘ ρ) := by
  have he (X : Batch k) : rewire k π ρ (save (X + stamp g pp t)) =
      save (route k π ρ X + stamp g pp (t ∘ ρ)) := by
    rw [rewire,readView_storeTranscript,← stamp_route]
    rfl
  rw [observe_mark,observe_mark]
  unfold Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Twin.fixed,mark,liftObserver,Function.comp_apply,bind_assoc,pure_bind,he,body_law]
  let P := rearrange k π ρ
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun X ↦ ?_
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (error_law k π ρ)
    (fun u ↦ mark g pp D (t ∘ ρ) (P X, binaryEmbed (s ∘ π) ᵥ* P X + u))
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at hr
  exact hr

theorem free_wiring :
    pull (rewire k π ρ) (Circuit.wires k) ⊆ Circuit.wires k := by
  rintro _ ⟨_,⟨_,⟨⟨i,j,l⟩,rfl⟩,rfl⟩,rfl⟩
  simp only [rewire,Function.comp_def,readView_storeTranscript]
  cases i with
  | none => exact ⟨_,⟨(none,column k π ρ j,l),rfl⟩,rfl⟩
  | some i => exact ⟨_,⟨(some (π i),column k π ρ j,l),rfl⟩,rfl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
