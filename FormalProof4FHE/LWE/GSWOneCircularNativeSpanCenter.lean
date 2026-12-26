import FormalProof4FHE.LWE.GSWOneCircularNativeOracleSecurity
import FormalProof4FHE.LWE.GSWOneCircularSwitchSpectrum

/-! # The centered matrix of conditional acceptance probabilities -/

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

local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)

/-- X is the unshifted stored batch and t selects a full GSW message. -/
noncomputable def response (d : offer) (X : Obs) (t : Ks) :=
  Pr[= true | d (save (X + stamp g pub t))].toReal

noncomputable def entry (hk : atRoot k ≤ k) (d : offer) (s t : Ks) :=
  Extrapolate.score (compressedView k hk s (stamp g pub t)) d

noncomputable def center (hk : atRoot k ≤ k) (d : offer) (s t : Ks) :=
  entry k hk d s t - 𝔼 u, entry k hk d u t

theorem entry_eq (hk : atRoot k ≤ k) (d : offer) (s t : Ks) :
    entry k hk d s t = expectation (draw k hk) fun F ↦ response k d (F s) t := by
  simp only [entry,Extrapolate.score,compressedView,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,response]

noncomputable def conditionalCell (hk : atRoot k ≤ k) (d : offer) (t : Ks) (T : Fin N → im) (z : im) :=
  𝔼 c : Matrix (Fin N) (Fin M) U, 𝔼 h : Recycle.Coins (m) M, 𝔼 H : Base k,
    expectation (matrixErrorSampler N (m) (narrow (atRoot k))) fun E ↦
    expectation (ProbComp.sampleIID M (fresh k)) fun e ↦
      response k d (expand (modulus k) c h (Matrix.of T * H + E),
        compressed (modulus_split k hk) h H z + e) t

theorem given_le (hk : atRoot k ≤ k) (d : offer) (t : Ks) (T : Fin N → im) (z : im) :
    |conditionalCell k hk d t T z| ≤ 1 := by
  have he {α : Type} [Fintype α] (P : ProbComp α) {f : α → ℝ}
      (h : ∀ a, |f a| ≤ 1) : |expectation P f| ≤ 1 := by
    have hz := abs_average P f (fun _ ↦ 0)
    simp only [expectation_const,sub_zero] at hz
    exact hz.trans ((Span.mono_E _ h).trans_eq (expectation_const P 1))
  have hu {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
      (h : ∀ a, |f a| ≤ 1) : |𝔼 a, f a| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty (fun a _ ↦ h a))
  unfold conditionalCell
  refine hu fun _ ↦ hu fun _ ↦ hu fun _ ↦ he _ fun _ ↦ he _ fun _ ↦ ?_
  unfold response
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem entry_given (hk : atRoot k ≤ k) (d : offer) (s t : Ks) :
    entry k hk d s t = 𝔼 T, conditionalCell k hk d t T (LeftoverHash.binarySubsetSum T s) := by
  rw [entry_eq]
  simp only [draw,Span.bind_E,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv Matrix.of _ _ fun T ↦ ?_
  rw [subset_eq]
  rfl

theorem shift_energy {I : Type} [Fintype I] [Nonempty I] (F : I → ℝ) (v : ℝ) :
    (∑ i, (F i - 𝔼 j, F j)^2) ≤ ∑ i, (F i - v)^2 := by
  let u := 𝔼 j, F j
  have h : ∑ i, (F i - u) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold u
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity),sub_self]
  calc
    _ ≤ (∑ i, (F i - u)^2) + ∑ _ : I, (u - v)^2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∑ i, (F i - v)^2 := by
      calc
        _ = _ + (2 * (u - v)) * ∑ i, (F i - u) := by rw [h,mul_zero,add_zero]
        _ = _ := by
          rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring

theorem column_energy (hk : atRoot k ≤ k) (d : offer) (t : Ks) :
    ∑ s, (center k hk d s t)^2 ≤ (Fintype.card (im) : ℝ) := by
  unfold center
  have he := NativeHints.energy _ (given_le k hk d t)
  simp only [NativeHints.deviation,← entry_given] at he
  exact (shift_energy (fun s ↦ entry k hk d s t) _).trans he

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
