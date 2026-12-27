import FormalProof4FHE.LWE.GSWOneCircularFreshLabelsEstimates

/-! # Control lists and the remaining internal products in the full game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshLabels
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
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)

/-! ## Candidate messages chosen from a different list for every key -/

section

variable {L J : Type} [Fintype J]

noncomputable def weights (A : L → Finset J) (s : L) (a : J) : ℝ :=
  if a ∈ A s then ((A s).card:ℝ)⁻¹ else 0

theorem average (A : L → Finset J) (s : L) (F : J → ℝ) :
    (∑ a, weights A s a * F a) = 𝔼 a ∈ A s, F a := by
  rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  simp only [weights,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]

theorem allowed (k r h : ℕ) (A : Bits (dimension k) → Finset J)
    (hpos : 0 < h) (hA : ∀ s, h ≤ (A s).card)
    (hj : Fintype.card J * 2^r ≤ 2^dimension k * h) :
    Kernel k r (weights A) (fun _ ↦ (h:ℝ)⁻¹) := by
  constructor
  · intro s a
    dsimp [weights]
    split <;> positivity
  · intro s
    have ht := average A s (fun _ ↦ 1)
    rw [Finset.expect_const (Finset.card_pos.mp (hpos.trans_le (hA s)))] at ht
    simpa only [mul_one] using ht
  · intro s a
    dsimp [weights]
    split
    · exact inv_anti₀ (by positivity) (by exact_mod_cast hA s)
    positivity
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_right_comm,
      ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact_mod_cast hj

theorem lists (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (A : Bits (dimension i) → Finset J) (h : ℕ) (D : J → ViewObserver i)
        (u v : J → HelperEntropy.Observation i),
        0 < h → (∀ s, h ≤ (A s).card) →
        Fintype.card J * 2^reserve i (dims (atRoot i)) ≤ 2^dimension i * h →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, 𝔼 a ∈ A s, |score (translated i s (u a)) (D a) -
          score (translated i s (v a)) (D a)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := pair dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro J hJ A m D u v hp hA hj hD
  have hh := hi J _ _ D u v (allowed i _ m A hp hA hj) hD
  simp_rw [average] at hh
  exact hh

theorem controls (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (A : Bits (dimension i) → Finset (Bits (dimension i)))
        (D : Bits (dimension i) → ViewObserver i) (u v : Bits (dimension i) → Bits (dimension i)),
        (∀ s, 2^reserve i (dims (atRoot i)) ≤ (A s).card) →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, 𝔼 a ∈ A s, |observe i (D a) s (u a) - observe i (D a) s (v a)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := lists dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro A D u v hA hD
  have hf : Fintype.card (Bits (dimension i)) = 2^dimension i := by simp [Bits]
  simp_rw [as_message]
  exact hi _ A _ D (fun a ↦ stamp _ _ (u a)) (fun a ↦ stamp _ _ (v a)) (by positivity)
    hA (by rw [hf]) hD

end

/-! ## Exterior controls and the affine part of the exact GSW signal -/

section

theorem exterior (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))),
        reserve i (dims (atRoot i)) ≤ U.card →
        ∀ (D : Label i U → ViewObserver i) (z : Label i U → HelperEntropy.Observation i),
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, |score (translated i s (z (record i U s))) (D (record i U s)) -
          observe i (D (record i U s)) s (blank i)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := deterministic dims hd hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro U ht D z hD
  have hh := hi _ (fit i _ U ht) (record i U)
  refine le_trans ?_ (add_le_add (hh z D hD)
    (hh (fun _ ↦ stamp (native i) (publicSamples i) (blank i)) D hD))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem affine (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))),
        reserve i (dims (atRoot i)) ≤ U.card →
        ∀ (D : Label i U → ViewObserver i) (A : Label i U → PlantedMasks.Mask i)
          (v : Label i U → Affine.Body i),
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, |observeBody i (D (record i U s)) s
          (binaryEmbed s ᵥ* A (record i U s) + v (record i U s)) -
          observe i (D (record i U s)) s (blank i)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := exterior dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro U ht D A v hD
  simp_rw [NativeHints.translate_body]
  exact hi U ht D (fun a ↦ (-A a,v a)) hD

theorem baseline (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))),
        reserve i (dims (atRoot i)) ≤ U.card →
        ∀ D, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        NativeHints.comparison i U D ≤ ε i := by
  obtain ⟨ε,he,h⟩ := exterior dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro U ht D hD
  simp only [NativeHints.comparison,NativeHints.proxy_body]
  exact hi U ht (fun _ ↦ D) (adjust i U) (fun _ ↦ hD)

theorem remaining (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (U : ∀ i, Finset (Fin (dimension i)))
    (hU : ∀ᶠ i in atTop, reserve i (dims (atRoot i)) ≤ (U i).card) :
    negligible (fun i ↦ ENNReal.ofReal (toZero i (D i) (restore i (U i) ∘ record i (U i)))) := by
  obtain ⟨ε,he,h⟩ := exterior dims hd hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hU] with i hi ht
  apply ENNReal.ofReal_le_ofReal
  refine (zero_bound i (D i) _).trans ?_
  simp only [Worst.PublicRelation.Lifted.discrepancy,Worst.PublicRelation.Lifted.difference,
    Function.comp_apply,as_message]
  have hh := hi (U i) ht (fun _ ↦ D i)
    (fun a ↦ stamp (native i) (publicSamples i) (restore i (U i) a)) (fun _ ↦ hD i)
  simp_rw [as_message] at hh
  exact hh

open NativeHints (penalty penalty_small comparison residual_bound)

theorem iff_internal (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hD : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i (dims (atRoot i)) ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (internalGap i (T i) (d i))) := by
  obtain ⟨ε,he,h⟩ := baseline dims hd hl P
  have ht : negligible (fun i ↦ ENNReal.ofReal (penalty i + comparison i (T i) (d i))) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add penalty_small he)
    filter_upwards [h,hT] with i hi ht
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (hi _ ht _ (hD i)))
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (residual_bound i (T i) (d i))).1]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h ht)
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (residual_bound i (T i) (d i))).2]

theorem circular_iff_internal (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, reserve i (dims (atRoot i)) ≤ (T i).card) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (internalGap i (T i) (d i))) :=
  ⟨fun h P d hD ↦ (iff_internal dims hd hl P d hD T hT).mp (h P d hD),
   fun h P d hD ↦ (iff_internal dims hd hl P d hD T hT).mpr (h P d hD)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshLabels
