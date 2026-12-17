import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDescriptions

/-! # From arbitrary short solutions to the ordinary public prefix test -/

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
local notation "Rad" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "sig" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Worst.Fragile (prefixTest prefixResponse prefix_menu)
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)
local notation "g" => native k
variable {r : ℕ → ℕ} (e : LayoutAt r k)
local notation "Ext" => Masks (modulus k) (N - r k) M
local notation "L" => HalfAt r k
local notation "U" => Bits (r k)
local notation "Y" => Bits (N - r k)
local notation "merge" => Restriction.join e Bool
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g pub

open Correction.Affine.Rigidity.Public.Rows (available index)
open Worst.Fragile (test test_iff)

def candidate (G : Algorithm k) := decode k ∘ unsigned k G

theorem support_eq (G : Algorithm k) (X : Batch k) :
    candidate k G (save X) = decode k (pair k (G (table k X))) := by
  have ht : encode k (save X) = table k X := by simp only [encode,raw,readView_storeTranscript]
  funext i
  apply Bool.eq_iff_iff.mpr
  change decide (G (encode k (save X)) (inr (inl i)) ≠ 0) = true ↔
    decide (-G (table k X) (inr (inl i)) ≠ 0) = true
  rw [ht,decide_eq_true_eq,decide_eq_true_eq,neg_ne_zero]

theorem passes_of_solution (hk : 3 ≤ k) (G : Algorithm k) (s t : Secret k) (X : Batch k)
    (hx : X ∈ support (freshKey s)) (hu : simultaneous k s X)
    (hy : validVec k (table k (replaceMessage k s t X)) (G (table k (replaceMessage k s t X)))) :
    test k (candidate k G) (save (replaceMessage k s t X)) = true := by
  have hd : candidate k G (save (replaceMessage k s t X)) = s := by
    rw [support_eq]
    have hm : 1 < modulus k := by
      unfold modulus
      exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
    let _ : Fact (1 < modulus k) := ⟨hm⟩
    rcases (hu t _).mp hy with h|h <;> rw [h] <;> funext i <;>
      cases hi : s i <;> simp [decode,pair,witness,binaryEmbed,hi]
  rw [test_iff,hd]
  intro j
  have ha := (project k hk (replaceMessage k s t X) _ (witness_valid k s t X hx)).2
  simpa only [Function.comp_apply,pair,witness,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    neg_neg,one_smul,Pi.sub_apply,index] using! ha (Fin.castLE (available k) j)

noncomputable def conditional (G : Algorithm k) (s t : Secret k) :=
  expectation (freshKey s) fun X ↦
    let T := table k (replaceMessage k s t X)
    if validVec k T (G T) then (1:ℝ) else 0

theorem conditional_bound (hk : 3 ≤ k) (G : Algorithm k) (s t : Secret k) :
    conditional k G s t ≤ checked k (candidate k G) s t + ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  refine le_trans ?_ (add_le_add le_rfl (simultaneous_bound k hk s))
  rw [checked,Extrapolate.score,PartialSearch.event,← expectation_add]
  unfold conditional expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (freshKey s)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    simp only [prefixTest,probOutput_pure,apply_ite ENNReal.toReal,ENNReal.toReal_one,
      ENNReal.toReal_zero,eq_comm (a := true)]
    by_cases hu : simultaneous k s X
    · rw [ite_eq_right (not_not.mpr hu),add_zero]
      split
      next hy => rw [ite_eq_left (passes_of_solution k hk G s t X hx hu hy)]
      split <;> norm_num
    rw [ite_eq_left hu]
    split <;> split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
