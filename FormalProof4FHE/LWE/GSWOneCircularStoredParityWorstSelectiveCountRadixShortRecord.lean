import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixCenter

/-! # Concentration of the binary measurements for a fixed seed -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


abbrev ShortRecord (j : ℕ) := Fin (size j) → Fin (4 * size j + 1)

def lowerCount (j : Fin D) := (ones (colBits k C j)).card / 2 - 2 * D

def shortRecord : ShortRecord k := fun j ↦
  ⟨min (4 * D) ((counts k C s j).val - lowerCount k C j),Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem recover_count (h : central k s C) (j : Fin D) :
    (shortRecord k s C j).val + lowerCount k C j = (counts k C s j).val := by
  have he := center_count k s C h j
  simp only [shortRecord,lowerCount]
  omega

theorem recover_record (t : Secret k) (hs : central k s C) (ht : central k t C)
    (h : shortRecord k s C = shortRecord k t C) : counts k C s = counts k C t := by
  funext j
  apply Fin.ext
  rw [← recover_count k s C hs,← recover_count k t C ht,h]

def bandCard := (4 * D + 1)^D

theorem band_card : Fintype.card (ShortRecord k) = bandCard k := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,bandCard]

theorem central_total (X : Record k → View k) :
    (∑ t : Secret k, if central k t C ∧ f (X (counts k C t)) = t then (1:ℝ) else 0) ≤
      bandCard k := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hi : Set.InjOn (fun t ↦ shortRecord k t C) (↑(Finset.univ.filter
      (fun t ↦ central k t C ∧ f (X (counts k C t)) = t)) : Set (Secret k)) := by
    intro a ha b hb he
    obtain ⟨ha₁,ha₂⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb₁,hb₂⟩ := (Finset.mem_filter.mp hb).2
    exact ha₂.symm.trans ((congrArg (f ∘ X) (recover_record k a C b ha₁ hb₁ he)).trans hb₂)
  rw [← Finset.card_image_of_injOn hi,← band_card]
  exact Nat.cast_le.mpr (Finset.card_le_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
