import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountLines
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileSolutionRetry

/-! # Joint changes preserving the signed SIS instance -/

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
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)



open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k


def moveView (Z : Batch k) (v : View k) := save (read v + Z)

def quiet (Z : Batch k) : Prop :=
  (∀ a, Z.1 a j₀ = 0) ∧ Z.2 j₀ = 0 ∧
  ∀ j, (∀ a, Z.1 a (TopBit.row k j) = 0) ∧ Z.2 (TopBit.row k j) = 0

variable (Z : Batch k) (hz : quiet k Z)
include hz

theorem same_instance (v : View k) :
    SignedSIS.matrix k (moveView k Z v) = SignedSIS.matrix k v := by
  apply congrArg (SignedSIS.augment k)
  have hm (j a) := (hz.2.2 j).1 a
  have hb (j) := (hz.2.2 j).2
  simp only [BinaryMatrix.table,moveView,unpack,readView_storeTranscript,Prod.fst_add,
    Prod.snd_add,Matrix.add_apply,Pi.add_apply,hz.1,hm,hb,add_zero]

theorem move_edit (u : Carry.IndexAt k) (v : View k) :
    moveView k Z (Carry.edit k (Carry.roll k u) v) =
    Carry.edit k (Carry.roll k u) (moveView k Z v) := by
  simp only [moveView,Carry.edit,unpack,readView_storeTranscript,
    Prod.fst_add,Prod.snd_add,Pi.add_apply,hz.2.1,add_zero]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = j₀ <;> simp [h,hz.2.1]

theorem move_erase (a : Option (Fin N)) (v : View k) :
    moveView k Z (eraseMap k a v) = eraseMap k a (moveView k Z v) := by
  cases a with
  | none => rfl
  | some l =>
    simp only [eraseMap,moveView,Homogeneous.clear,unpack,readView_storeTranscript,
      Prod.fst_add,Prod.snd_add,Pi.add_apply,hz.2.1,add_zero]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      abel
    funext j
    by_cases h : j = j₀ <;> simp [h,hz.2.1]

theorem move_transport (a : Option (Fin N)) (u : Carry.IndexAt k) (X : Batch k) :
    moveView k Z (transport k a u (save X)) = transport k a u (save (X + Z)) := by
  simp only [transport,Function.comp_apply,move_erase k Z hz,move_edit k Z hz]
  simp only [moveView,unpack,readView_storeTranscript]


omit hz in
theorem quiet_sub (U V : Batch k) (hu : quiet k U) (hv : quiet k V) : quiet k (U - V) := by
  refine ⟨fun a ↦ by simp [hu.1,hv.1],by simp [hu.2.1,hv.2.1],fun j ↦ ?_⟩
  exact ⟨fun a ↦ by simp [(hu.2.2 j).1,(hv.2.2 j).1],by simp [(hu.2.2 j).2,(hv.2.2 j).2]⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
