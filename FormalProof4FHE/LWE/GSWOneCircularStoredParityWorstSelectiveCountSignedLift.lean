import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountBorder

/-! # Signed lifts on the public prefix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k


def signedDigit (x : R) := x = 0 ∨ x = 1 ∨ x = -1

def supported (X : Batch k) := ∀ j : J, signedDigit k (entry k X j) ∧
  (j.2 ∉ Set.range (index k) → entry k X j = 0)

variable (H : HSeed k)

theorem signed_row (hh : Tensor.Difference.coversAll H) (y : Reduced k) :
    ∃ v : Body k, compress (index k) H v = y ∧
      ∀ j, signedDigit k (v j) ∧ (j ∉ Set.range (index k) → v j = 0) := by
  obtain ⟨a,b,rfl⟩ := hh y
  let V := fun t : Fin (Correction.Affine.Rigidity.Public.Rows.rows k) → Bool ↦
    Function.extend (index k) (binaryEmbed t : Vec (modulus k) _) (0 : Body k)
  have hv (t) : compress (index k) H (V t) = binarySubsetSum H t := by
    funext j
    simp [V,compress,vecMul,dotProduct,Function.Injective.extend_apply (index k).injective,
      binaryEmbed,binarySubsetSum,Finset.sum_apply,ite_apply,ite_mul]
  refine ⟨V a - V b,by rw [map_sub,hv,hv],?_⟩
  intro j
  by_cases h : j ∈ Set.range (index k)
  · refine ⟨?_,fun hn ↦ (hn h).elim⟩
    obtain ⟨i,rfl⟩ := h
    simp only [Pi.sub_apply,V,Function.Injective.extend_apply (index k).injective,binaryEmbed]
    split_ifs <;> simp [signedDigit]
  have hn : ¬∃ i, index k i = j := h
  simp [V,Function.extend,hn,signedDigit]

theorem signed_lift (hh : Tensor.Difference.coversAll H) (y : Yspace) :
    ∃ X : Batch k, Lift.project k H X = y ∧ supported k X := by
  choose v hv hs using signed_row k H hh
  refine ⟨(Matrix.of fun i ↦ v (y.1 i),v y.2),Prod.ext ?_ (hv y.2),?_⟩
  · exact Matrix.ext fun i j ↦ congrFun (hv (y.1 i)) j
  rintro ⟨_|i,j⟩
  · exact hs _ j
  exact hs _ j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
