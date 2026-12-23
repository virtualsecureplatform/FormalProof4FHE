import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstGroupSecurity

/-! # Statistical comparison with uniform data even given the secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)



open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open IntervalCover.Circuit.Gates (samples samples_eval)


variable [Fintype T] (E : Secret k → T → Prop)

noncomputable def testRate (P : Secret k → ProbComp (Batch k)) :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (P s)
    fun X ↦ if E s (read X) then (1:ℝ) else 0

noncomputable def gap :=
  |testRate k read E (fixedKey (fresh k)) - testRate k read E (fun _ ↦ $ᵗ Batch k)|

theorem upper (a : ℕ) (ha : ∀ t, (exceptions k read t).card ≤ a) :
    testRate k read E (fixedKey (fresh k)) ≤
      testRate k read E (fun _ ↦ $ᵗ Batch k) + (a:ℝ)/2^N := by
  let L : T → Finset (Secret k) := fun t ↦ Finset.univ.filter fun s ↦ E s t
  have he : testRate k read E (fixedKey (fresh k)) = hitRate k read L := by
    unfold testRate hitRate
    simp [L]
  rw [he]
  refine (Span.mono_E ($ᵗ Secret k) (fun s ↦ list_at k read s L)).trans ?_
  unfold testRate
  rw [swap,swap ($ᵗ Secret k) ($ᵗ Batch k)]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Batch k) ((a:ℝ)/2^N)]
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  have hc : expectation ($ᵗ Secret k)
      (fun s ↦ if s ∈ exceptions k read (read X) then (1:ℝ) else 0) ≤ (a:ℝ)/2^N := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Secret,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := ha (read X)
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact_mod_cast hh
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  by_cases hf : free k read s (read X) <;> by_cases ht : E s (read X) <;>
    simp [exposed,exceptions,L,hf,ht]

omit [Fintype T] in
theorem complement (P : Secret k → ProbComp (Batch k)) :
    testRate k read (fun s t ↦ ¬ E s t) P + testRate k read E P = 1 := by
  unfold testRate
  rw [← expectation_add]
  conv_rhs => rw [← expectation_const ($ᵗ Secret k) 1]
  apply congrArg (expectation _)
  funext s
  rw [← expectation_add]
  conv_rhs => rw [← expectation_const (P s) 1]
  apply congrArg (expectation _)
  funext X
  by_cases h : E s (read X) <;> simp [h]

theorem statistical (a : ℕ) (ha : ∀ t, (exceptions k read t).card ≤ a) :
    gap k read E ≤ (a:ℝ)/2^N := by
  have hp := upper k read E a ha
  have hn := upper k read (fun s t ↦ ¬ E s t) a ha
  have hr := complement k read E (fixedKey (fresh k))
  have hu := complement k read E (fun _ ↦ $ᵗ Batch k)
  unfold gap
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem grouped_statistical {U : ℕ → Type} [∀ j, Fintype (U j)] (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → U j)
    (G : ∀ j, U j → Fin (count j) → Fin (dimension j) → Fin (r j))
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ dimension j)
    (hg : ∀ j, grouped j (obs j) (G j))
    (test : ∀ j, Secret j → U j → Prop) :
    negligible (fun j ↦ ENNReal.ofReal (gap j (obs j) (test j))) := by
  refine negligible_of_eventuallyLE ?_ (scaled samples DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (statistical j _ _ _ (grouped_card j _ _ (hg j))).trans ?_
  simpa using (ratio j (b := 0) hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
