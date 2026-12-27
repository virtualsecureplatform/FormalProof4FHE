import FormalProof4FHE.LWE.GSWOneCircularAffineRelationsObserver

/-! # Conditioned comparisons for the original fresh GSW sampler -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AffineRelations

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

/-! ## Security with secret-dependent randomized labels -/

section

open FreshLabels (Kernel)
open FreshEntropy (reserve)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "fix" => observe k

variable {J : Type} [Fintype J] {r : ℕ} {p : Bits (dimension k) → J → ℝ} {b : J → ℝ}

noncomputable def cost (D : J → offer) (w : Ks → J → ℝ) :=
  𝔼 s, ∑ a, w s a * |fix (D a) s s - fix (D a) s (blank k)|

theorem transfer (hp : Kernel k r p b) (D : J → offer) (z : J → HelperEntropy.Observation k)
    (h : ∀ s a, 0 < p s a → |fix (D a) s s - score (translated k s (z a)) (D a)| ≤ fee k) :
    cost k D p ≤ fee k +
      𝔼 s, ∑ a, p s a * |score (translated k s (z a)) (D a) - fix (D a) s (blank k)| := by
  unfold cost
  conv_rhs => lhs; rw [← Fintype.expect_const (ι := Ks) (fee k)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  conv_rhs => lhs; rw [← one_mul (fee k),← hp.normalized s,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases (hp.nonneg s a).eq_or_lt with hz|ha
  · simp [← hz]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add (h s a ha) le_rfl)) ha.le

theorem prices (hp : Kernel k r p b) (D : J → offer)
    (hD : ∀ a, Constant k {s | 0 < p s a} (D a)) :
    ∃ z : J → HelperEntropy.Observation k,
      cost k D p ≤ fee k +
        𝔼 s, ∑ a, p s a * |score (translated k s (z a)) (D a) -
          score (translated k s (stamp (native k) Pub (blank k))) (D a)| := by
  choose z hz using fun a ↦ approximate k (hD a)
  refine ⟨z,?_⟩
  simp_rw [← NativeHints.as_message]
  exact transfer k hp D z fun s a hs ↦ hz a s hs

end

theorem conditioned (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J]
        (p : Bits (dimension i) → J → ℝ) (b : J → ℝ) (D : J → ViewObserver i),
        Kernel i (reserve i (dims (atRoot i))) p b →
        (∀ a, Mixture (StoredParity.Circuit.wires i) (D a) (P.eval i)) →
        (∀ a, Constant i {s | 0 < p s a} (D a)) → cost i D p ≤ ε i := by
  obtain ⟨ε,he,h⟩ := FreshLabels.pair dims hd hl P
  refine ⟨_,negligible_ofReal_add small he,?_⟩
  filter_upwards [h] with i hi
  intro J _ p b D hp hD hc
  obtain ⟨z,hz⟩ := prices i hp D hc
  exact hz.trans (add_le_add le_rfl (hi J p b D z _ hp hD))

end

/-! ## Full fresh security when the measurements become affine within classes -/

section

open FreshLabels (Kernel)
open FreshEntropy (reserve)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

variable {J : Type} [Fintype J] {r : ℕ} {p : Bits (dimension k) → J → ℝ} {b : J → ℝ}

theorem average (D : offer) (hp : Kernel k r p b) :
    adv D ≤ cost k (fun _ ↦ D) p := by
  rw [NativeHints.advantage_eq,cost]
  simp only [← Finset.sum_mul,hp.normalized,one_mul]
  exact Finset.abs_expect_le _ _

def Admits (D : offer) (r : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (p : Ks → J → ℝ) (b : J → ℝ),
    Kernel k r p b ∧ ∀ a, Constant k {s | 0 < p s a} D

theorem measured {D : offer} (hp : Kernel k r p b)
    {V : Type} [AddCommGroup V] (K : J → Y →+ V)
    (hr : ∀ a, Reads k D (K a))
    (hl : ∀ a, LinearOn k {s | 0 < p s a} (K a)) : Admits k D r :=
  ⟨J,inferInstance,p,b,hp,fun a ↦ of_linear k (hr a) (hl a)⟩

theorem labeled {D : offer} (a : Ks → J)
    (hj : Fintype.card J * 2^r ≤ 2^N)
    {V : Type} [AddCommGroup V] (K : Y →+ V)
    (hr : Reads k D K)
    (hl : ∀ j, LinearOn k {s | a s = j} K) : Admits k D r := by
  let w (s : Ks) (j : J) : ℝ := if a s = j then 1 else 0
  have hp : Kernel k r w (fun _ ↦ 1) := by
    constructor
    · intro s j
      dsimp [w]
      split <;> norm_num
    · intro s
      simp [w]
    · intro s j
      dsimp [w]
      split <;> norm_num
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast hj
  refine measured k hp (fun _ ↦ K) (fun _ ↦ hr) fun j ↦ ?_
  have h : {s | 0 < w s j} = {s | a s = j} := by
    ext s
    by_cases hs : a s = j <;> simp [w,hs]
  rw [h]
  exact hl j

end

/-- This conclusion compares the unmodified fresh key with its zero
branch. Only the class of tests is restricted. -/
theorem original (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (h : ∀ᶠ i in atTop, Admits i (D i) (reserve i (dims (atRoot i)))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hh⟩ := conditioned dims hd hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hh] with i hi hi'
  obtain ⟨J,hJ,p,b,hp,hc⟩ := hi
  exact ENNReal.ofReal_le_ofReal ((average i (D i) hp).trans
    (hi' J p b (fun _ ↦ D i) hp (fun _ ↦ hD i) hc))

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineRelations
