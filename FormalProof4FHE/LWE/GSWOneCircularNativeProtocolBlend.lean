import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolProtocols

/-! # Averaging over different response spaces without adding the ranks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open NativeSpan (fluctuation processed profile discrepancy Factored)
open Extrapolate (score)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

local notation "O" => StoredParity.Circuit.View k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

theorem rank_bound (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (B : Scores) (hr : (Matrix.of B).rank ≤ NativeHints.budget k)
    (hu : ∀ X s, |B X s| ≤ 1) : centered k hk B ≤ NativeHints.loss k := by
  obtain ⟨K,hK,h⟩ := NativeSpan.matrix_kernel (Matrix.of B)
  have he := NativeSpan.processed_factored k hk B K h
  have hp := NativeSpan.processed_square k hk B 1 hu
  rw [one_pow] at hp
  have hm : NativeSpan.squareMean (processed k hk B) * NativeSpan.mass K ≤
      NativeHints.budget k := by
    rw [hK]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hp).trans (Nat.cast_le.mpr hr)
  apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
  exact (NativeSpan.factored_bound _ he).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)) (by positivity)).trans (budget_le k hs))

variable {I : Type} [Fintype I]

noncomputable def blend (p : I → ℝ) (B : I → Scores) (X : Obs) (s : Ks) :=
  ∑ i, p i * B i X s

theorem blend_score (hk : atRoot k ≤ k) (p : I → ℝ) (B : I → Scores) (s : Ks) :
    fluctuation (processed k hk (blend k p B) s) s =
      ∑ i, p i * fluctuation (processed k hk (B i) s) s := by
  have he (T : Fin N → im) (z : im) : processed k hk (blend k p B) s T z =
      ∑ i, p i * processed k hk (B i) s T z := by
    simp only [processed,expectation,blend,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [fluctuation,NativeSpan.profile,he,Finset.expect_sum_comm,← Finset.mul_expect,
    mul_sub,Finset.sum_sub_distrib]

theorem centered_blend (hk : atRoot k ≤ k) (p : I → ℝ) (B : I → Scores)
    (hp : ∀ i, 0 ≤ p i) :
    centered k hk (blend k p B) ≤ ∑ i, p i * centered k hk (B i) := by
  simp only [centered,blend_score,Finset.mul_expect,← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ by rw [abs_mul,abs_of_nonneg (hp i)]

theorem centered_error (hk : atRoot k ≤ k) (A B : Scores) {η : ℝ}
    (h : ∀ X s, |A X s - B X s| ≤ η) :
    centered k hk A ≤ η + η + centered k hk B := by
  refine (NativeSpan.discrepancy_bound _ _).trans (add_le_add ?_ le_rfl)
  apply NativeSpan.discrepancy_uniform
  intro t T z
  refine (abs_average (NativeSpan.sampleGiven k hk T z) (fun X ↦ A X t) (fun X ↦ B X t)).trans ?_
  exact (Span.mono_E _ (fun X ↦ h X t)).trans_eq (expectation_const _ _)

theorem approximate_bound (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (A : Scores) {η : ℝ} (h : Approx A (NativeHints.budget k) η) :
    centered k hk A ≤ η + η + NativeHints.loss k := by
  obtain ⟨J,hJ,p,B,hp,ht,hr,hu,he⟩ := h
  refine (centered_error k hk A (blend k p B) he).trans (add_le_add le_rfl
    ((centered_blend k hk p B hp).trans ?_))
  conv_rhs => rw [← one_mul (NativeHints.loss k),← ht,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (rank_bound k hk hs _ (hr i) (hu i)) (hp i)

theorem uniform (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : Bits (dimension i) → ViewObserver i),
        Fits i D (P.eval i) → ∀ η, Approx (test i D) (NativeHints.budget i) η →
          ∀ t, gap i D t ≤ ε i + (η + η) := by
  obtain ⟨δ,hδ,hu⟩ := reduction hl P
  refine ⟨_,negligible_ofReal_add hδ loss_small,?_⟩
  filter_upwards [smaller,space,hu] with i hi hs ht
  intro D hd η he t
  have ha : Approx (table i D t) (NativeHints.budget i) η :=
    pull_approx he (fun X ↦ X + stamp (native i) (publicSamples i) t) id
  exact (ht hi D hd t).trans ((add_le_add le_rfl (approximate_bound i hi hs _ ha)).trans_eq
    (by ring))

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
