import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCoarse

/-! # Small permutations of genuine batches -/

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

local notation "rad" => wideRadius k
local notation "ideal" r => fixedRealView (p := publicSamples k) (native k)
  (UniformInterval.draw (modulus k) r) s
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
local notation "α" => share (count k) (wideRadius k) ((narrowPrecision k + GSWOneCircular.weight k))


def nearby (T : Batch k → Batch k) : Prop :=
  ∀ X, tiny k (binaryEmbed s ᵥ* ((T X).1 - X.1) - ((T X).2 - X.2))

theorem move_to (T : Batch k → Batch k) (X : Batch k) :
    phaseMove k s ((T X).1 - X.1)
      (0 - (binaryEmbed s ᵥ* ((T X).1 - X.1) - ((T X).2 - X.2))) X = T X := by
  apply Prod.ext <;> simp only [phaseMove] <;> abel

private theorem atom_mono {A : Type} [Fintype A] (μ : ProbComp A) (T V : A → A)
    (hi : Function.Injective T) (x : A) (hv : V x = T x) :
    (expectation μ fun X ↦ @ite ℝ (T X = T x) (Classical.propDecidable _) 1 0) ≤
    (expectation μ fun X ↦ @ite ℝ (id (V X) = T x) (Classical.propDecidable _) 1 0) := by
  apply Span.mono_E
  intro X
  split
  next he =>
    obtain rfl := hi he
    exact le_of_eq (ite_eq_left hv).symm
  split <;> norm_num

private theorem move_zero (Z : Table k) (d : Body k) (hd : tiny k d)
    (D : Batch k → ℝ) (hn : ∀ X, 0 ≤ D X) :
    α * (expectation (ideal rad) fun X ↦ D (phaseMove k s Z (0-d) X)) ≤
    expectation (ideal (rad+cap)) D := by
  simpa only [show ((0,0) : Batch k) = 0 from rfl,add_zero] using scaled_move k s Z 0 d hd D hn

theorem atom (T : Batch k → Batch k) (hi : Function.Injective T)
    (ht : nearby k s T) (x : Batch k) :
    α * (expectation (ideal rad) fun X ↦ @ite ℝ (T X = T x) (Classical.propDecidable _) 1 0) ≤
    expectation (ideal (rad+cap)) (fun X ↦ @ite ℝ (id X = T x) (Classical.propDecidable _) 1 0) := by
  have h := move_zero k s ((T x).1 - x.1) (binaryEmbed s ᵥ* ((T x).1 - x.1) - ((T x).2 - x.2)) (ht x)
    (fun Y ↦ @ite ℝ (id Y = T x) (Classical.propDecidable _) 1 0) (fun _ ↦ by split <;> norm_num)
  let V := phaseMove k s ((T x).1 - x.1) (0 - (binaryEmbed s ᵥ* ((T x).1 - x.1) - ((T x).2 - x.2)))
  exact le_trans (mul_le_mul_of_nonneg_left (atom_mono (ideal rad) T V hi x (move_to k s T x))
    (share_pos M rad cap)) h

theorem permute_event (T : Batch k → Batch k) (hi : Function.Injective T)
    (ht : nearby k s T) (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ if P (T X) then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) + slack k := by
  apply compare_wide k s (P ∘ T) P
  change α * (expectation (ideal rad) (fun X ↦ if P (T X) then (1:ℝ) else 0)) ≤
    expectation (ideal (rad+cap)) (fun X ↦ if P (id X) then 1 else 0)
  rw [Disclosure.partition k T _ P,Disclosure.partition k id _ P,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨x,rfl⟩ := (Finite.surjective_of_injective hi) t
  exact atom k s T hi ht x

theorem permute_lower (T : Batch k → Batch k) (hi : Function.Injective T)
    (ht : nearby k s T) (P : Batch k → Prop) :
    (expectation (key s) fun X ↦ if P X then (1:ℝ) else 0) ≤
    (expectation (key s) fun X ↦ if P (T X) then (1:ℝ) else 0) + slack k := by
  let e := Equiv.ofBijective T ⟨hi,Finite.surjective_of_injective hi⟩
  have hh : nearby k s e.symm := by
    intro x
    have h := ht (e.symm x)
    change tiny k (binaryEmbed s ᵥ* ((e (e.symm x)).1 - _) - ((e (e.symm x)).2 - _)) at h
    rw [Equiv.apply_symm_apply] at h
    intro j
    have he : binaryEmbed s ᵥ* ((e.symm x).1 - x.1) - ((e.symm x).2 - x.2) =
        -(binaryEmbed s ᵥ* (x.1 - (e.symm x).1) - (x.2 - (e.symm x).2)) := by
      rw [vecMul_sub,vecMul_sub]
      abel
    rw [he,Pi.neg_apply,LatticeCrypto.centeredRepr_natAbs_neg]
    exact h j
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using!
    permute_event k s e.symm e.symm.injective hh (P ∘ e)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
