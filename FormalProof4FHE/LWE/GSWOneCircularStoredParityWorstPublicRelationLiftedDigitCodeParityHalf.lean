import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityExposed
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Disclosing half the secret while testing only a short projection -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

theorem half_admissible (A : Finset (Fin N)) (ha : A.card = scale k ^ 5)
    (ht : (T \ A).card + depth k ≤ scale k ^ 5) :
    admissible k T j (readOnly k A) := by
  have hq : Q = (2:ℝ)^(scale k ^ 5) := by
    rw [hash_card,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · rw [hq]
    simp [ha]
  intro x
  let S := fiber k j (readOnly k A) x
  have hs : S ⊆ side k j true := Finset.filter_subset _ _
  have he (t u : U) (ht : t ∈ S) (hu : u ∈ S) (i : Fin N) (hi : i ∈ A) : t i = u i :=
    congrFun ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm) ⟨i,hi⟩
  refine ⟨hs,?_,?_⟩
  · change (S.card:ℝ) ≤ Q
    by_cases h : S.Nonempty
    · obtain ⟨t,ht⟩ := h
      have hh : S ⊆ (side k j true).filter (agreesOff k Aᶜ t) :=
        fun u hu ↦ Finset.mem_filter.mpr ⟨hs hu,fun i hi ↦ he t u ht hu i (Finset.notMem_compl.mp hi)⟩
      have hb := (Finset.card_le_card hh).trans (agreements_card k Aᶜ t _)
      have hn : N = 2 * scale k ^ 5 := by
        simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
          RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
      rw [Finset.card_compl,Fintype.card_fin,ha,hn,show 2 * scale k^5 - scale k^5 = scale k^5 by omega] at hb
      rw [hq]
      exact_mod_cast hb
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp
  intro t hmem
  have hh : S.filter (agreesOff k T t) ⊆ S.filter (agreesOff k (T \ A) t) := by
    intro u hu
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hm,fun i hi ↦ ?_⟩
    by_cases hi' : i ∈ A
    · exact he t u hmem hm i hi'
    exact hu i (fun h ↦ hi (Finset.mem_sdiff.mpr ⟨h,hi'⟩))
  have hb := (Finset.card_le_card hh).trans (agreements_card k (T \ A) t _)
  rw [hq]
  have hm : modulus k = 2 ^ depth k := by unfold modulus; rfl
  rw [hm,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (show ((S.filter (agreesOff k T t)).card:ℝ) ≤
    (2:ℝ)^(T \ A).card by exact_mod_cast hb) (by positivity : 0 ≤ (2:ℝ)^depth k)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
