import FormalProof4FHE.LWE.GSWOneCircularAffineRelationsSecurity

/-! # A uniform response shift from the integer relations on a class -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.RelationNoise

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open AffineRelations (group proxy fee terms)
open FreshLabels (Kernel)
open FreshEntropy (reserve)
open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)

/-! ## Uniform shifts on a different subgroup at every label -/

section

theorem maximize {S J : Type} [Fintype S] [Fintype J]
    (V : J → Type) [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]
    (p : S → J → ℝ) (F : S → ∀ a, V a → ℝ)
    {δ : ℝ} (h : ∀ z : ∀ a, V a, (𝔼 s, ∑ a, p s a * F s a (z a)) ≤ δ) :
    (𝔼 s, ∑ a, p s a * 𝔼 v, F s a v) ≤ δ := by
  choose z _ hz using fun a ↦ Finset.exists_max_image Finset.univ
    (fun v : V a ↦ 𝔼 s, p s a * F s a v) Finset.univ_nonempty
  refine le_trans ?_ (h z)
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v hv ↦ hz a v hv

theorem rotate {U : Type} [AddCommGroup U] (G : Submodule ℤ U) [Fintype G]
    (F L : U → ℝ) (b δ : ℝ) (v : U) (hv : v ∈ G)
    (h : ∀ w, |F (v+w) - L w| ≤ δ) :
    (𝔼 w : G, |F w - b|) ≤ δ + 𝔼 w : G, |L w - b| := by
  have ht : (𝔼 w : G, |F (v+w.val) - b|) = 𝔼 w : G, |F w - b| :=
    Fintype.expect_equiv (Equiv.addLeft (⟨v,hv⟩ : G)) _ _ fun _ ↦ rfl
  rw [← ht]
  refine le_trans (Finset.expect_le_expect fun w _ ↦
    (abs_sub_le (F (v+w.val)) (L w) b).trans (add_le_add (h _) le_rfl)) ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]

end

/-! ## A random response shift preserves every affine measurement -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "H" C:arg => group k C (StoredParity.signal (native k) (publicSamples k))

noncomputable def single (C : Set Ks) (D : offer) (s : Ks) (z : Y) :=
  𝔼 w : H C, |adj D s (sig s + w.val + z) - fix D s (blank k)|

noncomputable def ordinary (D : offer) (s : Ks) (A : Mask) (b : Y) :=
  |score (translated k s (-A,b)) D - fix D s (blank k)|

theorem prices (C : Set Ks) :
    ∃ (A : Mask) (b : Y), ∀ s ∈ C, ∀ D z,
      single k C D s z ≤ fee k + 𝔼 w : H C, ordinary k D s A (b+(w.val+z)) := by
  obtain ⟨A,b,h⟩ := proxy k C sig
  refine ⟨A,b,fun s hs D z ↦ ?_⟩
  obtain ⟨v,hv,h'⟩ := h s hs
  refine rotate (H C) (fun w ↦ adj D s (sig s + w + z))
    (fun w ↦ score (translated k s (-A,b+(w+z))) D) _ _ v hv ?_
  intro w
  rw [← add_assoc,add_assoc (sig s + v)]
  exact h' D (w+z)

variable {J : Type} [Fintype J] {r : ℕ} {p : Bits (dimension k) → J → ℝ} {b : J → ℝ}

noncomputable def error (p : Ks → J → ℝ) (C : J → Set Ks)
    (D : J → offer) (z : J → Y) :=
  𝔼 s, ∑ a, p s a * single k (C a) (D a) s (z a)

def Covers (p : Ks → J → ℝ) (C : J → Set Ks) :=
  ∀ s a, 0 < p s a → s ∈ C a

theorem comparison (hp : Kernel k r p b)
    (C : J → Set Ks) (hc : Covers k p C) (D : J → offer) (z : J → Y) :
    ∃ (A : J → Mask) (u : J → Y),
      error k p C D z ≤ fee k +
        𝔼 s, ∑ a, p s a * 𝔼 w : H (C a), ordinary k (D a) s (A a) (u a+(w.val+z a)) := by
  choose A u h using fun a ↦ prices k (C a)
  refine ⟨A,u,?_⟩
  unfold error
  conv_rhs => lhs; rw [← Fintype.expect_const (ι := Ks) (fee k)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  conv_rhs => lhs; rw [← one_mul (fee k),← hp.normalized s,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases (hp.nonneg s a).eq_or_lt with hz|ha
  · simp [← hz]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h a _ (hc _ _ ha) _ _) ha.le

end

end FormalProof4FHE.LWE.GSWOneCircular.RelationNoise
