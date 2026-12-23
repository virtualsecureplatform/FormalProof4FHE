import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixParts

/-! # Reducing the modulus of the full fresh batch -/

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


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

def shrink (X : Batch k) : SmallBatch := (downMask k X.1,downWord k ∘ X.2)

def liftSmall (X : SmallBatch) : Batch k := (upMask k X.1,upWord k ∘ X.2)

def smallKey : ProbComp (SmallBatch) := do
  let A ← $ᵗ (A₀)
  let e ← E
  return (A,binaryEmbed s ᵥ* A + reducedSignal k s + (downWord k ∘ e))

theorem shrink_eq (A : Table k) (e : Body k) :
    shrink k (removeParts k s Finset.univ (A,binaryEmbed s ᵥ* A + φ + e)) =
    (downMask k A,binaryEmbed s ᵥ* downMask k A + reducedSignal k s + (downWord k ∘ e)) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [shrink,removeParts,total_parts,vecMul_sub,Function.comp_apply,Pi.add_apply,Pi.sub_apply]
  rw [show (binaryEmbed s ᵥ* A) j + φ j + e j -
      (φ j - upWord k (reducedSignal k s j) +
        ((binaryEmbed s ᵥ* A) j - (binaryEmbed s ᵥ* upMask k (downMask k A)) j)) =
      e j + upWord k ((binaryEmbed s ᵥ* downMask k A) j + reducedSignal k s j) by
        rw [map_add,up_product]; abel,down_add_up,add_comm]

theorem cleared_law (P : (SmallBatch) → Prop) :
    partRate k s (P ∘ shrink k) Finset.univ =
      expectation (smallKey k s) fun X ↦ if P X then (1:ℝ) else 0 := by
  simp only [partRate,fixedRealView,GSWBinaryRandomization.realView,smallKey,Span.bind_E,
    expectation_pure,Function.comp_apply]
  rw [← uniform_down]
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  exact congrArg (fun Z ↦ if P Z then (1:ℝ) else 0) (shrink_eq k s A e)

theorem small_distance (P : (SmallBatch) → Prop) :
    |(expectation (key s) fun X ↦ if P (shrink k X) then (1:ℝ) else 0) -
      (expectation (smallKey k s) fun X ↦ if P X then (1:ℝ) else 0)| ≤ penalty k := by
  have h := part_distance k s (P ∘ shrink k) Finset.univ
  have he : partRate k s (P ∘ shrink k) ∅ =
      expectation (key s) fun X ↦ if P (shrink k X) then (1:ℝ) else 0 := by
    simp only [partRate,removeParts,Finset.sum_empty,sub_zero,Prod.mk.eta,Function.comp_apply]
  rw [he,cleared_law,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
