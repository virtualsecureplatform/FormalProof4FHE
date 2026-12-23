import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixBand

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


def colBits (j : Fin D) : Secret k := fun i ↦ C i j

theorem count_weight (j : Fin D) :
    2 * (counts k C s j).val + (ones (toggles k (colBits k C j) s)).card =
    (ones (toggles k (fun _ ↦ false) s)).card + (ones (colBits k C j)).card := by
  simp only [counts,ones,Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hs : s i <;> cases hc : C i j <;> simp [toggles,colBits,hs,hc]

def central := nearCenter k s (fun _ ↦ false) ∧ ∀ j, nearCenter k s (colBits k C j)

theorem center_count (hs : central k s C) (j : Fin D) :
    2 * (counts k C s j).val ≤ (ones (colBits k C j)).card + 4 * D ∧
    (ones (colBits k C j)).card ≤ 2 * (counts k C s j).val + 4 * D := by
  have h := count_weight k s C j
  have ha := band k s _ hs.1
  have hb := band k s _ (hs.2 j)
  omega

noncomputable def outsideRate :=
  expectation secrets fun t ↦ if central k t C then (0:ℝ) else 1

theorem center_bound (hk : 1 ≤ k) :
    outsideRate k C ≤ ((D:ℝ)+1) * (2*(1/2:ℝ)^k) := by
  let f₀ := fun (a t : Secret k) ↦ if nearCenter k t a then (0:ℝ) else 1
  rw [add_comm,add_mul,one_mul]
  have he : (∑ j, expectation secrets (f₀ (colBits k C j))) ≤
      (D:ℝ)*(2*(1/2:ℝ)^k) := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ band_loss k hk (colBits k C j))
  refine le_trans ?_ (add_le_add (band_loss k hk (fun _ ↦ false)) he)
  rw [← Span.sum_E,← expectation_add]
  apply Span.mono_E
  intro t
  have hn (j : Fin D) : 0 ≤ f₀ (colBits k C j) t := by unfold f₀; split <;> norm_num
  have h0 := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hn j
  by_cases h : nearCenter k t (fun _ ↦ false)
  · rw [ite_eq_left h,zero_add]
    split
    · exact h0
    next hc =>
      obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ l, nearCenter k t (colBits k C l) from fun ht ↦ hc ⟨h,ht⟩)
      have hm := Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ j)
      unfold f₀ at hm
      rw [ite_eq_right hj] at hm
      exact hm
  rw [ite_eq_right h,ite_eq_right (show ¬central k t C from fun hc ↦ h hc.1)]
  exact le_add_of_nonneg_right h0

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
