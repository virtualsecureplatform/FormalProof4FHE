import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldFamily

/-! # Star labels chosen after seeing the entire planted instance -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

noncomputable def menuRecovery (hk : 3 ≤ k) (r : Slots k)
    (p : Fin n → Pivot k) (L : Fin n → Schedule k)
    (g : Fin n → Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e C ↦ flag (∃ u a,
    g u a (cutSystem k C s e (starLabels k (p u) (L u) C s e)) = s))

theorem menu_union (hk : 3 ≤ k) (r : Slots k) (p : Fin n → Pivot k) (L : Fin n → Schedule k)
    (g : Fin n → Fin m → System k → Secret k) :
    menuRecovery k hk r p L g ≤
      ∑ u, labelRecovery k hk r (fun s e C ↦ starLabels k (p u) (L u) C s e) (g u) := by
  simp only [menuRecovery,labelRecovery,rowMean,← Span.sum_E,← Finset.expect_sum_comm]
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro C _
  let P (u : Fin n) := ∃ a, g u a
    (cutSystem k C s (rowNoise k hk r e) (starLabels k (p u) (L u) C s (rowNoise k hk r e))) = s
  change flag (∃ u, P u) ≤ ∑ u, flag (P u)
  have hn (u) (_ : u ∈ Finset.univ) : 0 ≤ flag (P u) := by unfold flag; split <;> norm_num
  by_cases h : ∃ u, P u
  · obtain ⟨u,hu⟩ := h
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ u))
    simp [flag,hu,show ∃ u, P u from ⟨u,hu⟩]
  rw [show flag (∃ u, P u) = 0 by simp [flag,h]]
  exact Finset.sum_nonneg hn

theorem menu_hint_hard (hl : Hard dimension) (P J M W : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (p : Fin (W.eval i) → Pivot i) (L : Fin (W.eval i) → Schedule i)
        (g : Fin (W.eval i) → Fin (M.eval i) → System i → Secret i),
        (∀ u, lowSchedule i (L u)) → (∀ u, scheduleReady i (L u) (P.eval i)) →
        (∀ u a o, Builds (systemWires i) {fun X ↦ g u a X o} (J.eval i)) →
        menuRecovery i hk r p L g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := star_hint_hard hl P J M
  refine ⟨_,scaled W hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r p L g ho hg hf
  refine (menu_union i hk r p L g).trans ?_
  refine le_trans (b := ∑ _ : Fin (W.eval i), ε i) (Finset.sum_le_sum ?_) ?_
  · exact fun u _ ↦ hi' hk r (p u) (L u) (g u) (ho u) (hg u) (hf u)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
