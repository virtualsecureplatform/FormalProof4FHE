import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedMatrix
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationRigidity

/-! # The whole lifted solution is unique up to sign with overwhelming probability -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open PublicRelation.Rigidity (exceptional exceptional_bound canonical)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

theorem determined (hk : 3 ≤ k) (X : Batch k) (y z : Vec k)
    (hy : validVec k (table k X) y) (hz : validVec k (table k X) z)
    (he : pair k y = pair k z) : y = z := by
  have ht := (kernel_iff k X y).mp hy.2.2
  rw [he,(kernel_iff k X z).mp hz.2.2] at ht
  have hd : gadgetBlock k *ᵥ (aux k y - aux k z) = tailVec k z - tailVec k y := by
    rw [mulVec_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (tailVec k z)]; exact ht.symm)
  have ha : aux k y = aux k z := by
    apply sub_eq_zero.mp
    apply no_difference k hk
    intro j
    rw [hd,Pi.sub_apply,two_mul]
    exact (centeredRepr_sub_natAbs_le _ _).trans
      (Nat.add_le_add (hz.2.1 (inr (inr (inr j)))) (hy.2.1 (inr (inr (inr j)))))
  rw [ha,add_right_inj] at ht
  funext i
  rcases i with _|i|i|i
  · exact congrArg Prod.fst he
  · exact neg_injective (congrFun (congrArg Prod.snd he) i)
  · exact congrFun ha i
  exact congrFun ht.symm i

theorem sign_valid (X : Batch k) (y : Vec k) (h : validVec k (table k X) y) :
    validVec k (table k X) (-y) := by
  refine ⟨neg_ne_zero.mpr h.1,fun i ↦ ?_,?_⟩
  · rw [Pi.neg_apply,centeredRepr_natAbs_neg]
    exact h.2.1 i
  rw [Matrix.mulVec_neg,h.2.2,neg_zero]


def uniqueSigns (s : Secret k) (X : Batch k) :=
  ∀ y, validVec k (table k X) y ↔ y = solution k X s ∨ y = -solution k X s

theorem rigid (hk : 3 ≤ k) (s : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s))
    (he : ¬exceptional k s X) : uniqueSigns k s X := by
  have hp := planted k s X hx
  have hm := sign_valid k X _ hp
  have hc : pair k (solution k X s) = canonical k s := by
    simp [pair,solution,canonical]
  have hn : pair k (-solution k X s) = -canonical k s := by
    rw [← hc]
    rfl
  intro y
  constructor
  · intro hy
    have ht := project k hk X y hy
    by_cases h : pair k y = canonical k s
    · exact Or.inl (determined k hk X y _ hy hp (h.trans hc.symm))
    have hh : pair k y = -canonical k s := by
      by_contra hu
      exact he ⟨_,ht,h,hu⟩
    exact Or.inr (determined k hk X y _ hy hm (hh.trans hn.symm))
  rintro (rfl|rfl)
  · exact hp
  exact hm

theorem unique_bound (hk : 3 ≤ k) (s : Secret k) :
    (expectation (freshKey s) fun X ↦ if ¬uniqueSigns k s X then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k + (1/2:ℝ)^k := by
  apply le_trans _ (exceptional_bound k hk s)
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (freshKey s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    by_cases h : exceptional k s X
    · rw [ite_eq_left h]
      split <;> norm_num
    simp [rigid k hk s X hx h,h]
  simp [probOutput_eq_zero_of_not_mem_support hx]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
