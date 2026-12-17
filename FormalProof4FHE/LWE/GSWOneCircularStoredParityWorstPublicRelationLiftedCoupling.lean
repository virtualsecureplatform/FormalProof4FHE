import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedIndependent
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedUnique

/-! # Simultaneous uniqueness for all encrypted messages on the same masks and errors -/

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

def replaceMessage (s t : Secret k) (X : Batch k) : Batch k :=
  (X.1,X.2 - Q s + gadgetBlock k *ᵥ message k t s)

def witness (s t : Secret k) (X : Batch k) : Vec k :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (-binaryEmbed s)
    (Sum.elim (message k t s) (tailVec k (solution k X s))))

theorem coupling (G : Algorithm k) (m : Secret k → Secret k) :
    attempt k G (fun s ↦ gadgetBlock k *ᵥ message k (m s) s) =
      expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
        let T := table k (replaceMessage k s (m s) X)
        if validVec k T (G T) then (1:ℝ) else 0 := by
  simp only [attempt,source,Pair.instanceDraw,shiftedTable,replaceMessage,fixedRealView,
    GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,Prod.mk_add_mk,add_zero]
  apply congrArg (expectation _)
  funext s
  apply congrArg (expectation _)
  funext A
  apply congrArg (expectation _)
  funext e
  have he : binaryEmbed s ᵥ* A + e = binaryEmbed s ᵥ* A + Q s + e - Q s := by abel
  rw [he]
  rfl

theorem witness_valid (s t : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s)) :
    validVec k (table k (replaceMessage k s t X)) (witness k s t X) := by
  have hp := planted k s X hx
  refine ⟨?_,?_,(kernel_iff k _ _).mpr ?_⟩
  · intro hz
    have hu : (1:R) = 0 := congrFun hz (inl ())
    have hm : 1 < modulus k := by
      unfold modulus
      exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
    let _ : Fact (1 < modulus k) := ⟨hm⟩
    exact one_ne_zero hu
  · rintro (_|i|i|j)
    · exact hp.2.1 (inl ())
    · exact hp.2.1 (inr (inl i))
    · change (centeredRepr (message k t s i)).natAbs ≤ E
      unfold message
      split
      · exact hp.2.1 (inl ())
      simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le E)
    exact hp.2.1 (inr (inr (inr j)))
  change (1:R) • (X.2 - Q s + gadgetBlock k *ᵥ message k t s) - (- -binaryEmbed s) ᵥ* X.1 =
    gadgetBlock k *ᵥ message k t s + (X.2 - StoredParity.center (native k) pub X.1 s)
  rw [neg_neg,one_smul,StoredParity.center]
  abel

def simultaneous (s : Secret k) (X : Batch k) :=
  ∀ t y, validVec k (table k (replaceMessage k s t X)) y ↔
    y = witness k s t X ∨ y = -witness k s t X

theorem all_messages (hk : 3 ≤ k) (s : Secret k) (X : Batch k) (hx : X ∈ support (freshKey s))
    (he : ¬exceptional k s X) : simultaneous k s X := by
  intro t y
  have hp := witness_valid k s t X hx
  have hm := sign_valid k _ _ hp
  have hc : pair k (witness k s t X) = canonical k s := by
    simp [pair,witness,canonical]
  have hn : pair k (-witness k s t X) = -canonical k s := by
    rw [← hc]
    rfl
  constructor
  · intro hy
    have ht := project k hk _ y hy
    have hu : accepts k X (pair k y) := by
      refine ⟨ht.1,fun j ↦ ?_⟩
      have hz : Q s (row j) = 0 := by rw [← signal_product,at_public]
      simpa only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,replaceMessage,
        Pi.add_apply,at_public,hz,sub_zero,add_zero] using! ht.2 j
    by_cases h : pair k y = canonical k s
    · exact Or.inl (determined k hk _ y _ hy hp (h.trans hc.symm))
    have hh : pair k y = -canonical k s := by
      by_contra h'
      exact he ⟨_,hu,h,h'⟩
    exact Or.inr (determined k hk _ y _ hy hm (hh.trans hn.symm))
  rintro (rfl|rfl)
  · exact hp
  exact hm

theorem simultaneous_bound (hk : 3 ≤ k) (s : Secret k) :
    (expectation (freshKey s) fun X ↦ if ¬simultaneous k s X then (1:ℝ) else 0) ≤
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
    simp [all_messages k hk s X hx h,h]
  simp [probOutput_eq_zero_of_not_mem_support hx]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
