import FormalProof4FHE.LWE.GSWOneCircularNativeSpanConditional

/-! # Approximating raw acceptance by bounded low rank tables -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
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

local notation "FieldTable" => Bits (dimension k) → (Fin (dimension k) → HelperEntropy.Image k) →
  HelperEntropy.Image k → ℝ

local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)

noncomputable def sampleGiven (hk : atRoot k ≤ k) (T : Fin N → im) (z : im) :
    ProbComp (Obs) := do
  let c ← $ᵗ Matrix (Fin N) (Fin M) U
  let h ← $ᵗ Recycle.Coins (m) M
  let H ← $ᵗ Base k
  let E ← matrixErrorSampler N (m) (narrow (atRoot k))
  let e ← ProbComp.sampleIID M (fresh k)
  return (expand (modulus k) c h (Matrix.of T * H + E),
    compressed (modulus_split k hk) h H z + e)

noncomputable def processed (hk : atRoot k ≤ k) (B : Scores) : FieldTable :=
  fun t T z ↦ expectation (sampleGiven k hk T z) fun X ↦ B X t

theorem processed_response (hk : atRoot k ≤ k) (d : offer) :
    processed k hk (response k d) = conditionalCell k hk d := by
  funext t T z
  simp only [processed,sampleGiven,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,conditionalCell]

theorem processed_square (hk : atRoot k ≤ k) (B : Scores) (L : ℝ)
    (h : ∀ X t, |B X t| ≤ L) : squareMean (processed k hk B) ≤ L^2 := by
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have he := abs_average (sampleGiven k hk T z) (fun X ↦ B X s) (fun _ ↦ 0)
  simp only [expectation_const,sub_zero] at he
  exact he.trans ((Span.mono_E _ fun X ↦ h X s).trans_eq (expectation_const _ _))

theorem processed_factored (hk : atRoot k ≤ k) (B : Scores) (K : Kernel)
    (h : ∀ X t, B X t = applyRow K t (B X)) :
    Factored (processed k hk B) (squareMean (processed k hk B) * mass K) := by
  apply via_kernel
  intro T z s
  unfold processed
  rw [mean_apply K s B (sampleGiven k hk T z)]
  exact congrArg (expectation _) (funext fun X ↦ h X s)

def Approximates (d : offer) (B : Scores) (η : ℝ) :=
  ∀ X t, |response k d X t - B X t| ≤ η

theorem processed_error (hk : atRoot k ≤ k) (d : offer) (B : Scores) {η : ℝ}
    (h : Approximates k d B η) :
    discrepancy (conditionalCell k hk d) (processed k hk B) ≤ η + η := by
  rw [← processed_response]
  apply discrepancy_uniform
  intro t T z
  refine (abs_average (sampleGiven k hk T z) (fun X ↦ response k d X t) (fun X ↦ B X t)).trans ?_
  exact (Span.mono_E _ (fun X ↦ h X t)).trans_eq (expectation_const _ _)

theorem close_of_projection (hk : atRoot k ≤ k) (d : offer) (B : Scores) (K : Kernel)
    {L η : ℝ} (hu : ∀ X t, |B X t| ≤ L) (hm : L^2 * mass K ≤ NativeHints.budget k)
    (he : ∀ X t, B X t = applyRow K t (B X)) (h : Approximates k d B η) :
    Close k hk d (η + η) := by
  refine ⟨processed k hk B,?_,processed_error k hk d B h⟩
  obtain ⟨I,hI,u,v,heq,ha⟩ := processed_factored k hk B K he
  exact ⟨I,hI,u,v,heq,ha.trans ((mul_le_mul_of_nonneg_right (processed_square k hk B L hu)
    (by unfold mass; positivity)).trans hm)⟩

def ApproxRank (d : offer) (η : ℝ) :=
  ∃ (B : Scores) (L : ℝ), (∀ X t, |B X t| ≤ L) ∧
    L^2 * (Matrix.of B).rank ≤ NativeHints.budget k ∧ Approximates k d B η

theorem approximate_rank_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, ApproxRank i (d i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditionalGap i (d i))) := by
  apply conditional_secure hl P d hd _ (negligible_ofReal_add hη hη)
  filter_upwards [h] with i hi
  intro ht
  obtain ⟨B,L,hu,hm,he⟩ := hi
  obtain ⟨K,hK,hk⟩ := matrix_kernel (Matrix.of B)
  exact close_of_projection i ht _ B K hu (by rw [hK]; exact hm) hk he

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
