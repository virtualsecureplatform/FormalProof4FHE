import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountPhase

/-! # Counting the effects of a line on a recovery path -/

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


variable (H : AddSubgroup (Body k)) (m : ℕ)

/-- A list of representatives may depend on the true secret and the path. -/
def fewEffects (t : L) : Prop :=
  ∃ C : Finset H, C.card ≤ m ∧ ∀ x : H, ∃ y ∈ C,
    protects k f s path t (↑x - (y : Body k))

def light (X : Batch k) : Prop :=
  f (save X) = s ∧ fewEffects k f s path H m (path X)

omit [Fintype L] in
theorem effect_count (hc : baseChange k i s ∈ H) (X : Batch k) :
    (if light k f s path H m X then (1:ℝ) else 0) ≤
    (m:ℝ) * 𝔼 b : H, if returns k f s path (↑b - baseChange k i s) X then (1:ℝ) else 0 := by
  let R := fun b : H ↦ returns k f s path (↑b - baseChange k i s) X
  let T := Finset.univ.filter R
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  split
  next h =>
    obtain ⟨hf,C,hn,ht⟩ := h
    let c : H := ⟨baseChange k i s,hc⟩
    have hu : (Finset.univ : Finset H) ⊆ C.biUnion (fun y ↦ T.image (fun u ↦ u+y-c)) := by
      intro x _
      obtain ⟨y,hy,he⟩ := ht x
      refine Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr ⟨x-y+c,?_,by abel⟩⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,hf,?_⟩
      simpa [c] using he
    have hh : Fintype.card H ≤ m * T.card := by
      rw [← Finset.card_univ]
      refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
      exact (Finset.sum_le_sum (fun y (_ : y ∈ C) ↦ Finset.card_image_le)).trans
        (by simpa using Nat.mul_le_mul_right T.card hn)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  positivity


theorem light_bound (hc : ∀ u, baseChange k i u ∈ H) (ε : ℝ)
    (he : ∀ b, Fragile.mass k (Fragile.near k (offset k f b) 0) ≤ ε) :
    Fragile.mass k (fun u ↦ light k f u path H m) ≤ (m:ℝ) * ε := by
  let P := fun (b : H) (u : Secret k) ↦ returns k f u path (↑b - baseChange k i u)
  refine le_trans (b := (m:ℝ) * 𝔼 b : H, Fragile.mass k (P b)) ?_ ?_
  · unfold Fragile.mass
    rw [Finset.expect_comm (s := (Finset.univ : Finset H)),Finset.mul_expect]
    apply Finset.expect_le_expect
    intro u _
    refine le_trans (b := expectation (key u) fun X ↦
      (m:ℝ) * 𝔼 b : H, if P b u X then (1:ℝ) else 0)
      (Span.mono_E _ (effect_count k f i u path H m (hc u))) ?_
    rw [expectation_const_mul]
    unfold expectation
    simp_rw [Finset.mul_expect]
    rw [← Finset.mul_expect,Finset.expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.expect_le Finset.univ_nonempty
  intro b _
  exact le_trans (Finset.expect_le_expect (fun u _ ↦ offset_bound k f i u path b)) (he b)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
