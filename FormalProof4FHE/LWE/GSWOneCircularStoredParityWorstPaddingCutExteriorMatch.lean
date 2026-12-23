import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorPatch

/-! # Finding a hidden block with few queried coordinates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


def inside (σ : Order d k) : Finset (Fin N) :=
  Finset.univ.image (fun i : Fin d ↦ σ (.inl i))

def separates (B : Fin n → Order d k) :=
  ∀ i j, i ≠ j → Disjoint (inside k (B i)) (inside k (B j))

theorem patch_matches (σ : Order d k) (U : Finset (Fin N)) (s t : Secret k)
    (h : matchingOn k (U ∩ inside k σ) s t) :
    matchingOn k U s (patchGuess k σ t (disclose k σ s)) := by
  intro i hi'
  obtain ⟨a,rfl⟩ := σ.surjective i
  cases a with
  | inl j =>
    have ht := h (σ (.inl j)) (Finset.mem_inter.mpr
      ⟨hi',Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
    simpa [patchGuess,disclose,Restriction.join] using ht
  | inr j => simp [patchGuess,disclose,Restriction.join]

theorem light_block (B : Fin n → Order d k) (hb : separates k B) (hn : 0 < n)
    (l : ℕ) (U : Finset (Fin N)) (hu : U.card ≤ n*l) :
    ∃ j, (U ∩ inside k (B j)).card ≤ l := by
  let V := fun j ↦ U ∩ inside k (B j)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) V := by
    intro i _ j _ hij
    exact (hb i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hs : ∑ j, (V j).card ≤ U.card := by
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
  by_contra! h
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hh : ∑ _j : Fin n, l < ∑ j, (V j).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ h j)
  exact (lt_irrefl (n*l)) (by simpa using hh.trans_le (hs.trans hu))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
