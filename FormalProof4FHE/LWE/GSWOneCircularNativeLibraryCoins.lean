import FormalProof4FHE.LWE.GSWOneCircularNativeLibraryAdaptive

/-! # Security from an average over the coins and the ideal input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy minimum loss negligible_loss)
open NativeInterior (Avoids)
open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "D" => dimension (atRoot k)
local notation "view" => StoredParity.Circuit.View k

open NativeBlock (Price)

variable {I L : Type}

open NativeAdaptive (mass Follows Efficient Padded Profiled missed)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-- The average, over the observer's coins, of its exception probability
on independent ideal inputs is bounded by η. -/
def Randomized (O : offer) (p r : ℕ) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → view → Bool) (ε : I → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Builds S {f i} p) ∧
    (∀ x, accept (O x) = ∑ i, w i * accept (pure (f i x))) ∧
    (∀ i, Limited k (f i) r (ε i)) ∧ (∑ i, w i * ε i) ≤ η

theorem small {O : offer} {p r : ℕ} {η : ℝ}
    (h : Randomized k O p r η) : Mixture S O p := by
  obtain ⟨I,hI,w,f,ε,hw,hs,hf,he,-⟩ := h
  exact ⟨I,hI,w,f,hw,hs,hf,he⟩

theorem finite (hk : D ≤ N) (P J : Polynomial ℕ) {δ η : ℝ}
    (hp : Price k (fresh k) D ((queryPoly (P + NativeAdaptive.price (gateBound J) + 1)).eval k) 1 δ)
    (hδ : 0 ≤ δ) (O : offer) (h : Randomized k O (P.eval k) (J.eval k) η) :
    |score realView O - score idealView O| ≤ ((N^2 + 1 : ℕ) : ℝ) * δ + (η + loss k) := by
  obtain ⟨I,hI,w,f,ε,hw,hs,hf,he,hv,hε⟩ := h
  have hm (T : ProbComp view) : score T O = ∑ i, w i * mass T (f i) :=
    Sketch.linear T O w (fun i x ↦ pure (f i x)) he
  rw [hm,hm,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let c := ((N^2 + 1 : ℕ) : ℝ) * δ
  calc
    _ ≤ ∑ i, w i * (c + (ε i + loss k)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left
        (NativeAdaptive.finite k P (NativeAdaptive.price (gateBound J)) hp hδ (f i) (hf i)
          (NativeAdaptive.of_profiled k _ (gateBound J) (profiled k hk _ J _ (hv i)))) (hw i)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      exact add_le_add le_rfl (add_le_add hε le_rfl)

theorem randomized (hl : Hard dimension) (P J : Polynomial ℕ)
    (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (O : ∀ i, ViewObserver i) (h : ∀ i, Randomized i (O i) (P.eval i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (O i))) := by
  obtain ⟨δ,hδ,hp⟩ :=
    NativeResize.pricing hl (queryPoly (P + NativeAdaptive.price (gateBound J) + 1)) 1
  have hm (B : Polynomial ℕ) :
      negligible (fun i ↦ ENNReal.ofReal (((B.eval i : ℕ) : ℝ) * δ i)) := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      using negligible_polynomial_mul hδ B
  have he := hm (size^2 + 1)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, size_eq] at he
  have hz := NativeFlip.zero_to_ideal hl P O (fun i ↦ small i (h i))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add he (negligible_ofReal_add hη negligible_loss)) hz)
  filter_upwards [hp, NativePatch.fits] with i hp' hs
  rw [Polynomial.eval_one] at hp'
  have hk : dimension (atRoot i) ≤ dimension i := by
    unfold NativePatch.size at hs
    omega
  apply ENNReal.ofReal_le_ofReal
  unfold advantage
  exact (abs_sub_le _ _ _).trans (add_le_add (finite i hk P J hp'.2 hp'.1 (O i) (h i))
    (abs_sub_comm _ _).le)

end FormalProof4FHE.LWE.GSWOneCircular.NativeLibrary
