import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountScaled

/-! # A single loss for arbitrarily many approximate translations -/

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
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
variable {L : Type} [Fintype L] (path : Batch k → L)


local notation "rad" => wideRadius k
local notation "ideal" r => fixedRealView (p := publicSamples k) (native k)
  (UniformInterval.draw (modulus k) r) s
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
local notation "α" => share (count k) (wideRadius k) ((narrowPrecision k + GSWOneCircular.weight k))

def tolerant (t : L) (b : Body k) : Prop :=
  ∃ d, tiny k d ∧ protects k f s path t (b-d)

def acceptedMove (b : Body k) (X : Batch k) : Prop :=
  f (save X) = s ∧ tolerant k f s path (path X) b

theorem wide_bound (b : Body k) :
    α * (expectation (ideal rad) fun X ↦ if acceptedMove k f s path b X then (1:ℝ) else 0) ≤
    (expectation (ideal (rad+cap)) fun X ↦ if f (save (X + (0,b))) = s then (1:ℝ) else 0) := by
  let obs := fun X : Batch k ↦ (path X,f (save X))
  let E := fun t : L × Secret k ↦ t.2 = s ∧ tolerant k f s path t.1 b
  let _ : DecidablePred E := fun a ↦ Classical.propDecidable (E a)
  let Y := fun X : Batch k ↦ X + (0,b)
  refine le_trans (b := expectation (ideal (rad+cap)) (fun X ↦
    @ite ℝ (E ((obs ∘ Y) X)) (Classical.propDecidable _) 1 0)) ?_ ?_
  · change α * (expectation (ideal rad) (fun X ↦ @ite ℝ (E (obs X)) (Classical.propDecidable _) 1 0)) ≤ _
    rw [Disclosure.partition k obs _ E,Disclosure.partition k (obs ∘ Y) _ E,Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    obtain ⟨he,d,hd,Z,hz⟩ := ht.2
    have hu := scaled_move k s Z b d hd (fun X ↦ @ite ℝ (obs X = t) (Classical.propDecidable _) 1 0)
      (fun _ ↦ by split <;> norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (share_pos _ _ _)) hu
    apply Span.mono_E
    intro X
    split
    next hx =>
      obtain ⟨ha,hb⟩ := hz X (congrArg Prod.fst hx) ((congrArg Prod.snd hx).trans he)
      have ht' : obs (phaseMove k s Z (b-d) X) = t := Prod.ext ha (hb.trans he.symm)
      rw [ite_eq_left ht']
    split <;> norm_num
  apply Span.mono_E
  intro X
  split
  next h => rw [ite_eq_left (show f (save (X + (0,b))) = s from h.1)]
  split <;> norm_num


private theorem combine_event {a b c d e : ℝ} (h₁ : a ≤ b + 2*e) (h₂ : c ≤ d + 2*e)
    {x : ℝ} (h₃ : x+c=1) (h₄ : b+d=1) : a ≤ x + 4*e := by linarith

private theorem swap_dec (P : Prop) (d : Decidable P) :
    @ite ℝ P (Classical.propDecidable _) 1 0 = @ite ℝ P d 1 0 := by
  rw [Subsingleton.elim (Classical.propDecidable P) d]

theorem compare_wide (A P : Batch k → Prop)
    (hw' : α * (expectation (ideal rad) fun X ↦ if A X then (1:ℝ) else 0) ≤
      (expectation (ideal (rad+cap)) fun X ↦ if P X then (1:ℝ) else 0)) :
    (expectation (key s) fun X ↦ if A X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) +
    4 * GSWOneCircular.overhead (count k) k := by
  have hz : tiny k 0 := by
    intro j
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le ((narrowPrecision k + GSWOneCircular.weight k)))
  have hw := scaled_move k s 0 0 0 hz
    (fun X ↦ if ¬P X then (1:ℝ) else 0) (by intro; split <;> norm_num)
  have he (X : Batch k) : phaseMove k s 0 (0-0) X = X := by simp [phaseMove]
  simp only [he,show ((0,0) : Batch k) = 0 from rfl,add_zero] at hw
  have h₁ := (remove_share k s A).trans
    (add_le_add hw' le_rfl)
  have hv := remove_share k s (fun X ↦ ¬P X)
  simp only [fun X ↦ swap_dec (¬P X) (instDecidableNot)] at hv
  have h₂ := hv.trans (add_le_add hw le_rfl)
  have h₃ := event_one k P (key s)
  have h₄ := event_one k P (ideal (rad+cap))
  exact combine_event h₁ h₂ h₃ h₄

theorem fresh_bound (b : Body k) :
    (expectation (key s) fun X ↦ if acceptedMove k f s path b X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if f (save (X + (0,b))) = s then (1:ℝ) else 0) +
    4 * GSWOneCircular.overhead (count k) k := by
  have e (X : Batch k) := swap_dec (f (save (X + (0,b))) = s) (inferInstance)
  have hw := wide_bound k f s path b
  simp_rw [← e] at hw ⊢
  exact compare_wide k s _ _ hw

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
