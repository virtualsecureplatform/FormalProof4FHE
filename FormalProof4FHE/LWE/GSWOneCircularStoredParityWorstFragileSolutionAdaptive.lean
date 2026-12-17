import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileSolutionProbe

/-! # Adaptive concentration for every signed solution of a planted instance -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)


local notation "read" => unpack g PP



variable {m : ℕ} (p : Fin (m+1) → Probe k)

/-- The event quantifies over all signed solutions, independently of how one is found. -/
def exceptionalSolution (v : View k) := possible k (fun s w ↦ detects k p s (read w)) v

theorem all_solutions_secure (hl : Hard depth) (L B : Polynomial ℕ)
    (P : ∀ j, Fin (L.eval j + 1) → Probe j)
    (hp : ∀ j i, selectionCost j (P j i).selector (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (exceptionalSolution j (P j)))) := by
  unfold exceptionalSolution
  apply possible_transfer
  intro a i
  have he := detects_secure L (transportBudget B)
    (fun j ↦ transportProbe j (a j) (i j) ∘ P j)
    (fun j l ↦ transport_cost j _ _ _ (hp j l)) hl
  simp only [transport_detects]
  exact he

variable (U : SignedSIS.Solver k)

noncomputable def regularSuccess :=
  plantedMass k (fun v ↦ SignedSIS.Solves k v (U v) ∧ ¬ exceptionalSolution k p v)

theorem regular_bounds :
    regularSuccess k p U ≤ SignedSIS.success k U ∧
    SignedSIS.success k U ≤ regularSuccess k p U + plantedMass k (exceptionalSolution k p) := by
  constructor
  · exact planted_mono k (A := fun v ↦ SignedSIS.Solves k v (U v) ∧ ¬ exceptionalSolution k p v)
      (B := fun v ↦ SignedSIS.Solves k v (U v)) (fun _ h ↦ h.1)
  unfold regularSuccess plantedMass SignedSIS.success Fibers.conditioned
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  unfold Fibers.above
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have ha (l r : Batch k → ℝ) :
      Conditional.mean k l + Conditional.mean k r = Conditional.mean k (fun x ↦ l x + r x) := by
    simp only [Conditional.mean,mul_add,Finset.sum_add_distrib]
  rw [ha]
  apply Trace.mono
  intro x
  unfold SignedSIS.hit
  by_cases hs : SignedSIS.Solves k (Relation.instanceView k s A x) (U (Relation.instanceView k s A x)) <;>
    by_cases ht : exceptionalSolution k p (Relation.instanceView k s A x) <;> simp [hs,ht]

theorem failure_regular (hl : Hard depth) (hf : ¬ Circular) :
    ∃ (C : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (C.eval j) (F j)) ∧
      ∀ (L B : Polynomial ℕ) (P : ∀ j, Fin (L.eval j + 1) → Probe j),
        (∀ j i, selectionCost j (P j i).selector (B.eval j)) →
        ¬ negligible (fun j ↦ ENNReal.ofReal (regularSuccess j (P j) (F j))) := by
  obtain ⟨C,F,hc,hn⟩ := (SignedSIS.failure_iff
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)).mp hf
  refine ⟨C,F,hc,?_⟩
  intro L B P hp hh
  exact hn (negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (regular_bounds j (P j) (F j)).2)
    (negligible_ofReal_add hh (all_solutions_secure hl L B P hp)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
