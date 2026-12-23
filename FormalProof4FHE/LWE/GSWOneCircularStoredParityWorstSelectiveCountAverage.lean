import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCycle

/-! # Averaging the low digits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


variable (P : Batch k → Prop)

theorem prefix_loss (m : ℕ) (hm : m ≤ N) :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if P (prefixCycle k B m X) then (1:ℝ) else 0) +
      (m:ℝ) * slack k := by
  induction m with
  | zero =>
    have hz (X : Batch k) : prefixCycle k B 0 X = X := by
      ext <;> simp [prefixCycle]
    simp only [hz,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ m ih =>
    let a : Fin N := ⟨m,hm⟩
    have h := permute_lower k s _ (row_inj k B a) (row_near k s B a)
      (fun X ↦ P (prefixCycle k B a.val X))
    simp only [prefix_next] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*_),← add_assoc]
    exact (ih (by omega)).trans (add_le_add h le_rfl)

noncomputable def penalty := ((N:ℝ)+1)*slack k

theorem penalty_small : negligible (fun j ↦ ENNReal.ofReal (penalty j)) := by
  simpa only [Polynomial.eval_add,Polynomial.eval_one,Tangent.Clique.Direct.Flip.Original.size_eq,
    Nat.cast_add,Nat.cast_one,penalty] using
    scaled (Tangent.Clique.Direct.Flip.Original.size+1) slack_small

open Correction.Affine.Rigidity.Public (swap)

theorem average_low :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
    (expectation ($ᵗ Batch k) fun A ↦ expectation (key s) fun X ↦
      if P (replug k A X) then (1:ℝ) else 0) + penalty k := by
  have e : (expectation ($ᵗ Batch k) fun A ↦ expectation (key s) fun X ↦
      if P (replug k (X+A) X) then (1:ℝ) else 0) =
      (expectation ($ᵗ Batch k) fun A ↦ expectation (key s) fun X ↦
      if P (replug k A X) then (1:ℝ) else 0) := by
    rw [swap ($ᵗ Batch k),swap ($ᵗ Batch k)]
    apply congrArg (expectation _)
    funext X
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    exact Fintype.sum_equiv (Equiv.addLeft X) _ _ fun _ ↦ rfl
  rw [← e]
  conv_lhs => rw [← expectation_const ($ᵗ Batch k) (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0)]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Batch k) (penalty k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro A
  have h := permute_lower k s _ (body_inj k A) (body_near k s A)
    (fun X ↦ P (prefixCycle k A N X))
  simp only [cycle_eq] at h
  rw [penalty,add_mul,one_mul,add_comm ((N:ℝ)*_),← add_assoc]
  exact (prefix_loss k s A P N le_rfl).trans (add_le_add h le_rfl)


local notation "read" => unpack (native k) (publicSamples k)
def plugView (v : View k) := save (replug k B (read v))

open Fragile (freshJoint)

theorem fix_low :
    ∃ A : Batch k, wins k f ≤ wins k (f ∘ plugView k A) + penalty k := by
  obtain ⟨A,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun A ↦ wins k (f ∘ plugView k A)) Finset.univ_nonempty
  refine ⟨A,le_trans (b := (expectation ($ᵗ Batch k) fun C ↦
    wins k (f ∘ plugView k C)) + penalty k) ?_ ?_⟩
  · simp only [wins_joint,freshJoint,Span.bind_E,expectation_pure,Function.comp_apply,
      plugView,unpack,readView_storeTranscript]
    rw [swap ($ᵗ Batch k)]
    conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) (penalty k)]
    rw [← expectation_add]
    apply Span.mono_E
    intro t
    have hd (p : Prop) (d : Decidable p) :
        @ite ℝ p d 1 0 = @ite ℝ p (Classical.propDecidable _) 1 0 := by
      rw [Subsingleton.elim d (Classical.propDecidable p)]
    have h := average_low k t (fun X ↦ f (save X) = t)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · apply congrArg (expectation _)
      funext X
      exact hd _ _
    apply congrArg (· + penalty k)
    apply congrArg (expectation _)
    funext C
    apply congrArg (expectation _)
    funext X
    exact (hd _ _).symm
  · refine add_le_add ?_ le_rfl
    rw [← expectation_const ($ᵗ Batch k) (wins k (f ∘ plugView k A))]
    exact Span.mono_E _ fun C ↦ ha C (Finset.mem_univ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
