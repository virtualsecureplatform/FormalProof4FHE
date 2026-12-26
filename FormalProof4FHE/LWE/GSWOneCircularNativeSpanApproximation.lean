import FormalProof4FHE.LWE.GSWOneCircularNativeSpanKernel

/-! # Approximating the response on every unshifted batch -/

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

/-- K can mix the responses to all full messages with arbitrary real weights.
These weights are used only to prove the bound. -/
def Approximation (d : offer) (K : Kernel) (η : ℝ) :=
  ∀ (X : Obs) (t : Ks), |response k d X t - applyRow K t (response k d X)| ≤ η

theorem mean_apply {I J : Type} [Fintype I] [Fintype J] (K : I → I → ℝ) (s : I)
    (F : J → I → ℝ) (μ : ProbComp J) :
    applyRow K s (fun t ↦ expectation μ (fun j ↦ F j t)) =
      expectation μ (fun j ↦ applyRow K s (F j)) := by
  simp only [applyRow,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem entry_approximation (hk : atRoot k ≤ k) (d : offer) (K : Kernel) {η : ℝ}
    (h : Approximation k d K η) (s t : Ks) :
    |entry k hk d s t - applyRow K t (entry k hk d s)| ≤ η := by
  have he : entry k hk d s =
      fun u ↦ expectation (draw k hk) (fun F ↦ response k d (F s) u) :=
    funext (entry_eq k hk d s)
  rw [he,mean_apply K t (fun F : Ks → Obs ↦ response k d (F s)) (draw k hk)]
  refine (abs_average (draw k hk) _ _).trans ?_
  conv_rhs => rw [← expectation_const (draw k hk) η]
  apply Span.mono_E
  intro F
  exact h (F s) t

theorem centered_approximation (hk : atRoot k ≤ k) (d : offer) (K : Kernel) {η : ℝ}
    (h : Approximation k d K η) (s t : Ks) :
    |center k hk d s t - applyRow K t (center k hk d s)| ≤ η + η := by
  have he : applyRow K t (center k hk d s) =
      applyRow K t (entry k hk d s) - 𝔼 u, applyRow K t (entry k hk d u) := by
    simp only [applyRow,center,mul_sub,Finset.sum_sub_distrib,Finset.mul_expect,
      Finset.expect_sum_comm]
  rw [he,center,sub_sub_sub_comm,← Finset.expect_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add (entry_approximation k hk d K h s t)
    ((Finset.abs_expect_le _ _).trans ?_))
  exact Finset.expect_le Finset.univ_nonempty fun u _ ↦ entry_approximation k hk d K h u t

theorem diagonal_approximation (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (d : offer) (K : Kernel) {η : ℝ} (hm : mass K ≤ NativeHints.budget k)
    (h : Approximation k d K η) :
    diagonal k d ≤ NativeHints.loss k + (η + η) := by
  have he := (abs_le.mp (remainder_bound k hk hs d K hm)).2
  refine (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl ?_)
  rw [remainder,dite_eq_left hk]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun s _ ↦ centered_approximation k hk d K h s s)

theorem approximation_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, ∃ K, mass K ≤ NativeHints.budget i ∧ Approximation i (d i) K (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (diagonal_error hl P d hd)
    (negligible_ofReal_add loss_small (negligible_ofReal_add hη hη)))
  filter_upwards [smaller,space,h] with i hi hs he
  obtain ⟨K,hm,hk⟩ := he
  apply ENNReal.ofReal_le_ofReal
  linarith only [diagonal_approximation i hi hs _ K hm hk,
    le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i) -
      diagonal i (d i))]

theorem linear_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ K, mass K ≤ NativeHints.budget i ∧
      ∀ X t, response i (d i) X t = applyRow K t (response i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply approximation_secure hl P d hd (fun _ ↦ 0) (by simp only [ENNReal.ofReal_zero]; exact negligible_zero)
  filter_upwards [h] with i hi
  obtain ⟨K,hm,hK⟩ := hi
  exact ⟨K,hm,fun X t ↦ by rw [← hK,sub_self,abs_zero]⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
