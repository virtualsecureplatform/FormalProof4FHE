import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyIsolatedSolver

/-! # Recovering the complete key on isolated inputs and comparing success rates -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

open PublicRelation.System (Algorithm complete FitsAll complete_gates)
variable (p : Partition k)
local notation "coins" => ($ᵗ Padding k)
local notation "seeds" => ($ᵗ Seeds k)

def compatible (Z : Batch k) (a : Label k) (C : Challenge k) (Y : Batch k) :=
  visible k Y = Z ∧ (p (flags k Y)).1 = a ∧
  syndrome k s Y ((assemble k).symm C).1 = ((assemble k).symm C).2.2

/-- Finite search specification. No circuit size bound is assumed. -/
noncomputable def restore (Z : Batch k) (a : Label k) (C : Challenge k) : Batch k :=
  if h : ∃ Y, compatible k s p Z a C Y then h.choose else Z

theorem restore_eq (X : Batch k) (H : Seeds k) (A : Padding k)
    (hu : unique k p (flags k X) H) :
    restore k s p (visible k X) (p (flags k X)).1 (instanceOf k s X H A) = X := by
  have hx : ∃ Y, compatible k s p (visible k X) (p (flags k X)).1
      (instanceOf k s X H A) Y := by
    refine ⟨X,rfl,rfl,?_⟩
    rw [instanceOf,Equiv.symm_apply_apply]
  rw [restore,dite_eq_left hx]
  suffices ∀ Y, compatible k s p (visible k X) (p (flags k X)).1
      (instanceOf k s X H A) Y → Y = X from this _ hx.choose_spec
  intro Y hh
  unfold compatible at hh
  rw [instanceOf,Equiv.symm_apply_apply] at hh
  exact unique_key k s p X Y H hu hh.1 hh.2.1 hh.2.2

variable (G : Algorithm k)

noncomputable def replay : Strategy k := fun t Z a C ↦
  witness k (proposal k G (restore k t p Z a C))

theorem accepts_iff (X : Batch k) (H : Seeds k) (A : Padding k) :
    accepts k s p (replay k p G) H A X ↔
      unique k p (flags k X) H ∧
      solves k (instanceOf k s X H A) (witness k (proposal k G X)) := by
  unfold accepts hit replay
  by_cases h : unique k p (flags k X) H
  · rw [restore_eq k s p X H A h]
  simp [h]

noncomputable def checkAt (X : Batch k) :=
  expectation seeds fun H ↦ expectation coins fun A ↦
    if accepts k s p (replay k p G) H A X then (1:ℝ) else 0

theorem replay_eq :
    rate k p (replay k p G) =
      expectation ($ᵗ Secret k) fun t ↦ expectation (key t) (checkAt k t p G) := by
  unfold rate rateAt checkAt
  apply congrArg (expectation _)
  funext t
  have he (H) : (expectation coins fun A ↦ expectation (key t) fun X ↦
      if accepts k t p (replay k p G) H A X then (1:ℝ) else 0) =
      expectation (key t) fun X ↦ expectation coins fun A ↦
        if accepts k t p (replay k p G) H A X then (1:ℝ) else 0 := swap _ _ _
  simp_rw [he]
  exact swap _ _ _

theorem replay_upper : rate k p (replay k p G) ≤ full k G := by
  rw [replay_eq]
  apply Span.mono_E
  intro t
  apply Span.mono_E
  intro X
  apply Span.mono_E
  intro H
  apply Span.mono_E
  intro A
  rw [accepts_iff]
  split_ifs <;> norm_num
  tauto

set_option maxHeartbeats 800000 in
theorem replay_lower (f : Guess k) :
    wins k f ≤ 2 * rate k p (replay k p (complete k f)) := by
  rw [replay_eq,mean_score,← expectation_const_mul]
  apply Span.mono_E
  intro t
  rw [Worst.score,chance,← RandomCheck.indicator,expectation_map,← expectation_const_mul]
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (key t)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    next h =>
      have he : proposal k (complete k f) X = errors k t X := by
        funext j
        simp only [proposal,complete,System.tailVec,raw,readView_storeTranscript,System.extend,
          Sum.elim_inr,liftGuess,h,System.remVec,one_smul,errors]
      have hc (H A) : accepts k t p (replay k p (complete k f)) H A X ↔
          unique k p (flags k X) H := by
        rw [accepts_iff,he,and_iff_left (witness_valid k t X hx H A)]
      simp only [checkAt,hc,expectation_const]
      linarith only [isolation k p (flags k X)]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (by dsimp only; split <;> norm_num)))
  simp [probOutput_eq_zero_of_not_mem_support hx]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
