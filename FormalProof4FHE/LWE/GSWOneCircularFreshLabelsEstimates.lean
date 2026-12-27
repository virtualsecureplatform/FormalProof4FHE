import FormalProof4FHE.LWE.GSWOneCircularFreshEntropySecurity

/-! # Translated LWE and GSW with a bounded guessing probability -/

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

/-! ## A guessing bound for randomized labels of a uniform binary key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

local notation "Card" => (Fintype.card (Bits (dimension k)) : ℝ)

variable {J : Type} [Fintype J]

noncomputable def joint (p : Ks → J → ℝ) (a : J) (s : Ks) : ℝ :=
  p s a / Card

structure Kernel (r : ℕ) (p : Ks → J → ℝ) (b : J → ℝ) : Prop where
  nonneg : ∀ s a, 0 ≤ p s a
  normalized : ∀ s, (∑ a, p s a) = 1
  cap : ∀ s a, p s a ≤ b a
  cost : (∑ a, b a) * (2:ℝ)^r ≤ 2^N

theorem card_keys : Card = 2^N := by
  simp [Bits]

theorem source {r : ℕ} {p : Ks → J → ℝ} {b : J → ℝ} (hp : Kernel k r p b) :
    Source k (joint k p) (fun a ↦ b a / Card) := by
  refine of_cap k _ _ (fun a s ↦ div_nonneg (hp.nonneg _ _) (by positivity)) ?_
    (fun a s ↦ div_le_div_of_nonneg_right (hp.cap _ _) (by positivity))
  unfold joint
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div,hp.normalized,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

theorem price {r : ℕ} {p : Ks → J → ℝ} {b : J → ℝ} (hp : Kernel k r p b) :
    (∑ a, b a / Card) ≤ (1/2:ℝ)^r := by
  rw [← Finset.sum_div,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,card_keys]
  exact hp.cost

noncomputable def deviation (D : offer) (z : Obs) (s : Ks) : ℝ :=
  |score (testLaw s z) D - score idealView D|

theorem rewrite (p : Ks → J → ℝ) (D : J → offer) (z : J → Obs) :
    error k (joint k p) D z =
      𝔼 s, ∑ a, p s a * deviation k (D a) (z a) s := by
  rw [error,Finset.sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [joint,deviation,div_mul_eq_mul_div,← Finset.sum_div]

end

theorem randomized (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (p : Bits (dimension i) → J → ℝ) (b : J → ℝ) (D : J → ViewObserver i)
        (z : J → HelperEntropy.Observation i),
        Kernel i (reserve i (dims (atRoot i))) p b →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, ∑ a, p s a * deviation i (D a) (z a) s) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := advice dims hd hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro J hJ p b D z hp hD
  rw [← rewrite]
  exact hi J _ _ D z (source i hp) (price i hp) hD

theorem deterministic (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J],
        Fintype.card J * 2^reserve i (dims (atRoot i)) ≤ 2^dimension i →
        ∀ (a : Bits (dimension i) → J) (z : J → HelperEntropy.Observation i)
          (D : J → ViewObserver i),
        (∀ j, Mixture (StoredParity.Circuit.wires i) (D j) (P.eval i)) →
        (𝔼 s, deviation i (D (a s)) (z (a s)) s) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := randomized dims hd hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro J hJ ht a z D hD
  let p : Bits (dimension i) → J → ℝ := fun s j ↦ if a s = j then 1 else 0
  have hp : Kernel i (reserve i (dims (atRoot i))) p (fun _ ↦ 1) := by
    constructor
    · intro s j
      dsimp [p]
      split <;> norm_num
    · intro s
      simp [p]
    · intro s j
      dsimp [p]
      split <;> norm_num
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact_mod_cast ht
  have hh := hi J p (fun _ ↦ 1) D z hp hD
  simpa only [p,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using hh

/-! ## Two translations or two GSW messages selected by randomized labels -/

section

theorem pair (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (p : Bits (dimension i) → J → ℝ) (b : J → ℝ) (D : J → ViewObserver i)
        (u v : J → HelperEntropy.Observation i),
        Kernel i (reserve i (dims (atRoot i))) p b →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, ∑ a, p s a * |score (translated i s (u a)) (D a) -
          score (translated i s (v a)) (D a)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := randomized dims hd hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro J hJ p b D u v hp hD
  refine le_trans ?_ (add_le_add (hi J p b D u hp hD) (hi J p b D v hp hD))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)) (hp.nonneg s a)

theorem messages (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (p : Bits (dimension i) → J → ℝ) (b : J → ℝ) (D : J → ViewObserver i)
        (u v : J → Bits (dimension i)),
        Kernel i (reserve i (dims (atRoot i))) p b →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (𝔼 s, ∑ a, p s a * |observe i (D a) s (u a) - observe i (D a) s (v a)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := pair dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro J hJ p b D u v hp hD
  simp_rw [as_message]
  exact hi J p b D (fun a ↦ stamp _ _ (u a)) (fun a ↦ stamp _ _ (v a)) hp hD

theorem fit (k r : ℕ) (U : Finset (Fin (dimension k))) (h : r ≤ U.card) :
    Fintype.card (Label k U) * 2^r ≤ 2^dimension k := by
  have hn := Finset.card_le_univ U
  simp only [Fintype.card_fin] at hn
  simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshLabels
