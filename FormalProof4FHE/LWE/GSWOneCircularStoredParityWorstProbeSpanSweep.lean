import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanRemaining

/-! # XOR over all guesses and free translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

variable {α β : Type}

def sweep [Fintype α] (f : α → Bool) := dot Finset.univ f (fun _ ↦ true)

theorem sweep_plus [Fintype α] (f g : α → Bool) :
    sweep (fun i ↦ f i ^^ g i) = (sweep f ^^ sweep g) :=
  dot_add _ f g _

theorem sweep_zero [Fintype α] : sweep (fun _ : α ↦ false) = false := by
  simpa using sweep_plus (fun _ : α ↦ false) (fun _ ↦ false)

theorem sweep_single [Fintype α] (x : α) (b : Bool) :
    sweep (fun i ↦ if i = x then b else false) = b := by
  cases b
  · simp [sweep_zero]
  · simpa [sweep] using dot_unit Finset.univ x (fun _ ↦ true)

theorem sweep_exchange [Fintype α] [Fintype β] (f : α → β → Bool) :
    sweep (fun i ↦ sweep (f i)) = sweep (fun j ↦ sweep (fun i ↦ f i j)) := by
  suffices ∀ T : Finset β,
      sweep (fun i ↦ dot T (f i) (fun _ ↦ true)) =
      dot T (fun j ↦ sweep (fun i ↦ f i j)) (fun _ ↦ true) from this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [dot,sweep_zero]
  | @insert j T hj ih =>
    simp only [dot_insert T j hj,Bool.and_true,sweep_plus,ih]


def binary (b : Bool) : ZMod 2 := if b then 1 else 0

theorem sweep_sum [Fintype α] (f : α → Bool) :
    binary (sweep f) = ∑ x, binary (f x) := by
  unfold sweep
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp [dot,binary]
  | @insert i T hi ih =>
    rw [dot_insert T i hi,Bool.and_true,Finset.sum_insert hi,← ih]
    cases f i <;> cases dot T f (fun _ ↦ true) <;> decide

theorem sweep_cancel [Fintype α] (f : α → Bool) (τ : α → α)
    (hi : Function.Involutive τ) (hn : ∀ x, τ x ≠ x) (he : ∀ x, f (τ x) = f x) :
    sweep f = false := by
  have hz : binary (sweep f) = 0 := by
    rw [sweep_sum]
    refine Finset.sum_involution (fun x _ ↦ τ x) ?_ (fun x _ _ ↦ hn x)
      (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hi x)
    intro x _
    rw [he]
    cases f x <;> decide
  cases h : sweep f
  · rfl
  rw [h] at hz
  exact absurd hz (by decide)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
