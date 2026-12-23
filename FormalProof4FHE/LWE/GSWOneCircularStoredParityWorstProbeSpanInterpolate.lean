import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothJudge
import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegreeRules

/-! # Interpolation of a vector-valued Boolean response -/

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

variable {r n : ℕ}

def probes (r : ℕ) : ℕ → Finset (Prediction.Bits r)
  | 0 => {origin r}
  | d+1 => (probes r d ×ˢ (Finset.univ : Finset (Option (Fin r)))).image
      fun z ↦ Option.elim z.2 z.1 (fun i ↦ Degree.flip i z.1)

theorem probes_card (r d : ℕ) : (probes r d).card ≤ (r+1)^d := by
  induction d with
  | zero => simp [probes]
  | succ d ih =>
    rw [probes,pow_succ]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ih

theorem probe_keep {d : ℕ} {x : Prediction.Bits r} (h : x ∈ probes r d) :
    x ∈ probes r (d+1) :=
  Finset.mem_image.mpr ⟨(x,none),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩

theorem probe_origin (r d : ℕ) : origin r ∈ probes r d := by
  induction d with
  | zero => simp [probes]
  | succ _ ih => exact probe_keep ih

def plus (x y : Prediction.Bits n) : Prediction.Bits n := fun i ↦ x i ^^ y i

theorem interpolate (d : ℕ) (F : Prediction.Bits r → Prediction.Bits n)
    (h : ∀ i, Degree.Low d (fun x ↦ F x i))
    (V : Prediction.Bits n → Prop) (add : ∀ a b, V a → V b → V (plus a b))
    (base : ∀ x ∈ probes r d, V (F x)) (x : Prediction.Bits r) : V (F x) := by
  induction d generalizing F x with
  | zero =>
    rw [show F x = F (origin r) from funext fun i ↦ h i x _]
    exact base _ (probe_origin r _)
  | succ d ih =>
    have step (i : Fin r) (y : Prediction.Bits r) (hy : V (F y)) : V (F (Degree.flip i y)) := by
      let G := fun a ↦ plus (F a) (F (Degree.flip i a))
      have hg := ih G (fun l ↦ h l i) (fun a ha ↦ add _ _ (base _ (probe_keep ha))
        (base _ (Finset.mem_image.mpr ⟨(a,some i),Finset.mem_product.mpr
          ⟨ha,Finset.mem_univ _⟩,rfl⟩))) y
      have he : plus (F y) (G y) = F (Degree.flip i y) := by funext l; simp [G,plus]
      exact he ▸ add _ _ hy hg
    let patch := fun T : Finset (Fin r) ↦ fun j ↦ if j ∈ T then x j else false
    suffices ∀ T, V (F (patch T)) by simpa [patch] using this Finset.univ
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have he : patch ∅ = origin r := by funext j; simp [patch,origin]
      rw [he]
      exact base _ (probe_origin r _)
    | @insert i T hi hp =>
      cases hx : x i
      · have he : patch (insert i T) = patch T := by
          funext j
          by_cases hj : j = i <;> simp [patch,hj,hx,hi]
        rwa [he]
      have he : patch (insert i T) = Degree.flip i (patch T) := by
        funext j
        by_cases hj : j = i <;> simp [patch,hj,hx,hi,Degree.flip]
      rw [he]
      exact step i _ hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
