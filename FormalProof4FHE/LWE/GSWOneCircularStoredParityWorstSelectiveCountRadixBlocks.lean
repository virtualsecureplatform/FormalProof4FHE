import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSimultaneous

/-! # Simultaneous alternatives in every block of a polynomial list -/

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


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)


def outsideBits := N - (charge k + k)
def multiplicity := scale k ^ D

abbrev BlockTest (j : ℕ) := Secret j → Fin (outsideBits j) → Bool

variable {r : ℕ} (tags : Fin r → BlockTest k)

theorem block_room (hk : 31 ≤ k) : room k (outsideBits k) (multiplicity k) := by
  have hb : charge k + k ≤ N := by
    refine (charge_bound k hk).trans ?_
    rw [dimension_exact]
    exact (Nat.pow_le_pow_right (by unfold scale; omega) (by decide : 4 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  unfold room multiplicity outsideBits
  rw [Nat.mul_assoc,Nat.mul_comm (scale k ^ D)]
  refine (Nat.mul_le_mul_left _ (quota_saving k (by omega))).trans ?_
  rw [← pow_add,Nat.sub_add_cancel hb]

def everyBlock : Prop :=
  relevant k f Q s (save (A,b (counts k C s))) = s ∧
    ∀ j, shared k f s C Q (tags j) (multiplicity k) A b

noncomputable def allFraction :=
  expectation secrets fun t ↦ if everyBlock k f t C Q A b tags then (1:ℝ) else 0

theorem all_le : allFraction k f C Q A b tags ≤ tapeRate k f C Q A b := by
  apply Span.mono_E
  intro t
  unfold everyBlock
  split_ifs <;> grind

noncomputable def missing :=
  if relevant k f Q s (save (A,b (counts k C s))) = s ∧ ¬ shared k f s C Q tag m A b
    then (1:ℝ) else 0

theorem missing_bound (hk : 31 ≤ k) (hr : room k l m) :
    (expectation secrets fun t ↦ missing k f t C Q tag m A b) ≤ excluded k := by
  have he : (expectation secrets fun t ↦ missing k f t C Q tag m A b) +
      sharedFraction k f C Q tag m A b = tapeRate k f C Q A b := by
    rw [sharedFraction,← expectation_add,tapeRate]
    apply congrArg (expectation _)
    funext t
    simp only [missing,shared,matchesTape]
    split_ifs <;> grind
  refine le_of_add_le_add_right (a := sharedFraction k f C Q tag m A b) ?_
  rw [he,add_comm,excluded,← add_assoc]
  exact tagged_tape_bound k f C Q tag m A b (by omega) hr

theorem list_bound_block (hk : 31 ≤ k) :
    tapeRate k f C Q A b ≤ allFraction k f C Q A b tags + (r:ℝ)*excluded k := by
  have hm : (∑ j, expectation secrets (fun t ↦
      missing k f t C Q (tags j) (multiplicity k) A b)) ≤ (r:ℝ)*excluded k := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
      missing_bound k f C Q (tags j) (multiplicity k) A b hk (block_room k hk))
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [allFraction,← Span.sum_E,← expectation_add]
  apply Span.mono_E
  intro t
  have hn (j) : 0 ≤ missing k f t C Q (tags j) (multiplicity k) A b := by
    unfold missing
    split <;> norm_num
  have hz := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hn j
  split
  · next h =>
      split
      · exact le_add_of_nonneg_right hz
      next he =>
        obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, shared k f t C Q (tags j)
          (multiplicity k) A b from fun hg ↦ he ⟨h,hg⟩)
        have hl := Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ j)
        have hx : missing k f t C Q (tags j) (multiplicity k) A b = 1 :=
          ite_eq_left ⟨h,hj⟩
        rw [hx] at hl
        rwa [zero_add]
  exact add_nonneg (by split <;> norm_num) hz

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
