import FormalProof4FHE.LWE.GSWOneCircularFreshEntropyBatch

/-! # Fresh LWE under arbitrary leakage and counts of exceptional secrets -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i * (ε i + (1/2:ℝ)^i))) := by
  have h := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  have ht := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) (negligible_ofReal_add h h))
  refine negligible_of_le ?_ ht
  intro i
  rw [loss,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,mul_assoc,mul_assoc,two_mul]
  exact le_rfl

theorem advice (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (μ : J → Bits (dimension i) → ℝ) (b : J → ℝ) (D : J → ViewObserver i)
        (z : J → HelperEntropy.Observation i),
        Source i μ b → (∑ a, b a) ≤ (1/2:ℝ)^reserve i (dims (atRoot i)) →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        error i μ D z ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := BinaryAux.transfer dims hd hl P
  refine ⟨_,small hε,?_⟩
  filter_upwards [h] with i hi
  intro J hJ μ b D z hs hb hD
  have he := bound i (dims (atRoot i)) D z (fun a ↦ hi _ (hD a)) μ b hs
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pay i _ b hb))
    (by unfold loss; positivity))

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Weights" => Bits (dimension k) → ℝ

theorem flat (d : ℕ) (D : offer) (z : Obs) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) (A : Finset (Bits (dimension k)))
    (ha : 2^reserve k d ≤ A.card) :
    (𝔼 s ∈ A, |score (testLaw s z) D - score idealView D|) ≤ loss k * (ε + Half) := by
  let μ : Unit → Weights := fun _ s ↦ if s ∈ A then (A.card:ℝ)⁻¹ else 0
  let b : Unit → ℝ := fun _ ↦ (A.card:ℝ)⁻¹
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) ha
  have hs : Source k μ b := by
    refine of_cap k _ _ (fun _ _ ↦ by dsimp [μ]; split <;> positivity) ?_ ?_
    · simp [μ,hp.ne']
    intro a s
    simp only [μ,b]
    split <;> first | exact le_rfl | positivity
  have hb : (∑ a, b a) ≤ (1/2:ℝ)^reserve k d := by
    simp only [b,Fintype.sum_unique,one_div,inv_pow]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ha)
  have he := (bound k d (fun _ ↦ D) (fun _ ↦ z) (fun _ ↦ hc) μ b hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pay k _ b hb)) (by unfold loss; positivity))
  rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  simpa only [error,Fintype.sum_unique,μ,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum] using he

noncomputable def exceptions (D : offer) (z : Obs) (δ : ℝ) :=
  Finset.univ.filter fun s : Ks ↦ δ < |score (testLaw s z) D - score idealView D|

theorem tail {A : Type} [Fintype A] (g : A → ℝ) (δ : ℝ) (r : ℕ) (hr : 0 < r)
    (h : ∀ T₀ : Finset A, r ≤ T₀.card → (𝔼 s ∈ T₀, g s) ≤ δ) :
    (Finset.univ.filter fun s ↦ δ < g s).card < r := by
  by_contra! hn
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (hr.trans_le hn)
  exact (h _ hn).not_gt (Finset.lt_expect (fun _ hu ↦ (Finset.mem_filter.mp hu).2.le)
    ⟨s,hs,(Finset.mem_filter.mp hs).2⟩)

theorem count_exceptions (d : ℕ) (D : offer) (z : Obs) {ε : ℝ}
    (hc : SourceRank.Close k d D ε) :
    (exceptions k D z (loss k * (ε + Half))).card < 2^reserve k d := by
  exact tail (fun s ↦ |score (testLaw s z) D - score idealView D|) _ (2^reserve k d)
    (by positivity) (flat k d D z hc)

end

theorem rare (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (D : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ z, (exceptions i D z (ε i)).card < 2^reserve i (dims (atRoot i)) := by
  obtain ⟨ε,hε,h⟩ := BinaryAux.transfer dims hd hl P
  refine ⟨_,small hε,?_⟩
  filter_upwards [h] with i hi
  exact fun D hD z ↦ count_exceptions i _ D z (hi D hD)

end FormalProof4FHE.LWE.GSWOneCircular.FreshEntropy
