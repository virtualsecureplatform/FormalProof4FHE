import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountTolerant

/-! # Approximate offsets drawn from any fixed finite distribution -/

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


noncomputable def slack := 4 * GSWOneCircular.overhead (count k) k

theorem slack_small : negligible (fun j ↦ ENNReal.ofReal (slack j)) := by
  have h := scaled 4 GSWOneCircular.native_overhead_negligible
  simpa only [slack,Polynomial.eval_ofNat,Nat.cast_ofNat] using h

theorem slack_pos : 0 ≤ slack k := by
  unfold slack GSWOneCircular.overhead Reduction.loss
  positivity

theorem approximate_offset (b : Body k) :
    Fragile.mass k (fun t ↦ acceptedMove k f t path (b - baseChange k i t)) ≤
    Fragile.mass k (Fragile.near k (offset k f b) 0) + slack k := by
  unfold Fragile.mass
  conv_rhs => rhs; rw [← Finset.expect_const (s := Finset.univ (α := Secret k))
    Finset.univ_nonempty (slack k)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro t _
  refine (fresh_bound k f t path _).trans (add_le_add ?_ le_rfl)
  apply Span.mono_E
  intro X
  split
  next h =>
    have hz : Fragile.near k (offset k f b) 0 t X := by
      refine ⟨i,?_⟩
      have he : X - removed k (grid k i) t + (0,b) = X + (0,b - baseChange k i t) := by
        rw [baseChange,Fragile.removed_eq]
        exact Prod.ext (by simp) (by simp only [Prod.snd_add,Prod.snd_sub]; abel)
      simp [offset,unpack,altered,readView_storeTranscript,he,h,Fragile.distance]
    rw [ite_eq_left hz]
  split <;> norm_num

variable {Y : Type} [Fintype Y] [Nonempty Y] (b : Y → Body k) (m : ℕ)

noncomputable def matching (t : L) :=
  𝔼 y, if tolerant k f s path t (b y - baseChange k i s) then (1:ℝ) else 0

def matchesOften (X : Batch k) : Prop :=
  f (save X) = s ∧ 1 ≤ (m:ℝ) * matching k f i s path b (path X)

theorem matching_bound (ε : ℝ)
    (he : ∀ z, Fragile.mass k (Fragile.near k (offset k f z) 0) ≤ ε) :
    Fragile.mass k (fun u ↦ matchesOften k f i u path b m) ≤ (m:ℝ) * (ε + slack k) := by
  let P := fun (y : Y) (u : Secret k) ↦ acceptedMove k f u path (b y - baseChange k i u)
  refine le_trans (b := (m:ℝ) * 𝔼 y, Fragile.mass k (P y)) ?_ ?_
  · unfold Fragile.mass
    rw [Finset.expect_comm (s := (Finset.univ : Finset Y)),Finset.mul_expect]
    apply Finset.expect_le_expect
    intro u _
    refine le_trans (b := expectation (key u) fun X ↦
      (m:ℝ) * 𝔼 y, if P y u X then (1:ℝ) else 0) ?_ ?_
    · apply Span.mono_E
      intro X
      split
      next h =>
        simp only [P,acceptedMove,h.1,true_and]
        exact h.2
      exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num)
    rw [expectation_const_mul]
    unfold expectation
    simp_rw [Finset.mul_expect]
    rw [← Finset.mul_expect,Finset.expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  exact (approximate_offset k f i path (b y)).trans (add_le_add (he _) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
