import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSignal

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

def carryPart (A : Table k) : I → Body k
  | none => φ - fun j ↦ upWord k (reducedSignal k s j)
  | some i => fun j ↦ (binaryEmbed s i : R) * (A i j - upWord k (downWord k (A i j)))

theorem part_small (A : Table k) (i : I) : tiny k (carryPart k s A i) := by
  cases i with
  | none => exact signal_small k s
  | some i =>
    intro j
    simp only [carryPart,up_down,sub_sub_cancel,binaryEmbed]
    split
    · rw [one_mul]
      exact (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
        ((Nat.mod_lt _ (chunk_pos k)).le.trans (Nat.le_add_left _ _))
    rw [zero_mul]
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le (narrowPrecision k + W))

def removeParts (t : Finset (I)) (X : Batch k) : Batch k :=
  (X.1,X.2 - ∑ i ∈ t, carryPart k s X.1 i)

def removeOne (i : I) (X : Batch k) : Batch k := (X.1,X.2 - carryPart k s X.1 i)

theorem remove_injective (i : I) : Function.Injective (removeOne k s i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [removeOne,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [sub_left_inj.mp h]

theorem remove_near (i : I) : nearby k s (removeOne k s i) := by
  intro X
  simp only [removeOne,sub_self,vecMul_zero,zero_sub]
  rw [show -(X.2 - carryPart k s X.1 i - X.2) = carryPart k s X.1 i by abel]
  exact part_small k s X.1 i

noncomputable def partRate (P : Batch k → Prop) (t : Finset (I)) :=
  expectation (key s) fun X ↦ if P (removeParts k s t X) then (1:ℝ) else 0

theorem part_distance (P : Batch k → Prop) (t : Finset (I)) :
    |partRate k s P ∅ - partRate k s P t| ≤ (t.card:ℝ) * slack k := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have he (X : Batch k) : removeParts k s t (removeOne k s i X) =
        removeParts k s (Insert.insert i t) X := by
      simp only [removeParts,removeOne,Finset.sum_insert hi,sub_add_eq_sub_sub]
    let Q := fun X ↦ P (removeParts k s t X)
    have ha := permute_lower k s _ (remove_injective k s i) (remove_near k s i) Q
    have hb := permute_event k s _ (remove_injective k s i) (remove_near k s i) Q
    simp only [Q,he] at ha hb
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ (partRate k s P t) _).trans
      (add_le_add ih (abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ha,sub_le_iff_le_add'.mpr hb⟩))

theorem total_parts (A : Table k) :
    (∑ i, carryPart k s A i) =
      φ - (fun j ↦ upWord k (reducedSignal k s j)) +
      binaryEmbed s ᵥ* (A - upMask k (downMask k A)) := by
  rw [Fintype.sum_option]
  funext j
  simp only [Pi.add_apply,Finset.sum_apply,carryPart,vecMul,dotProduct,Matrix.sub_apply,
    upMask,downMask,Matrix.of_apply]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
