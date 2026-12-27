import FormalProof4FHE.LWE.GSWOneCircularRelationNoiseAveraging

/-! # Comparing the shifted fresh key to the original one -/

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

/-! ## Unrestricted polynomial observers with uniform shifts from integer relations -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "H" C:arg => group k C (StoredParity.signal (native k) (publicSamples k))
local notation "obs" => HelperEntropy.Observation k

def Bound (r g : ℕ) (γ : ℝ) :=
  ∀ (J : Type) [Fintype J] (p : Ks → J → ℝ) (b : J → ℝ)
    (C : J → Set Ks) (D : J → offer) (z : J → Y),
    Kernel k r p b → Covers k p C →
    (∀ a, Mixture wire (D a) g) → error k p C D z ≤ γ

def Pricing (r g : ℕ) (γ : ℝ) :=
  ∀ (J : Type) [Fintype J] (p : Ks → J → ℝ) (b : J → ℝ)
    (D : J → offer) (u v : J → obs),
    Kernel k r p b →
    (∀ a, Mixture wire (D a) g) →
    (𝔼 s, ∑ a, p s a * |score (translated k s (u a)) (D a) -
      score (translated k s (v a)) (D a)|) ≤ γ

theorem finite {g r : ℕ} {γ : ℝ} (h : Pricing k r g γ) :
    Bound k r g (fee k + γ) := by
  intro J hJ p b C D z hp hc hd
  obtain ⟨A,u,hh⟩ := comparison k hp C hc D z
  refine hh.trans (add_le_add le_rfl ?_)
  refine maximize (fun a ↦ ↥(H (C a))) p
    (fun s a w ↦ ordinary k (D a) s (A a) (u a+(w.val+z a))) (fun w ↦ ?_)
  unfold ordinary
  simp_rw [as_message]
  exact h J p b D (fun a ↦ (-A a,u a+((w a).val+z a)))
    (fun _ ↦ stamp (native k) Pub (blank k)) hp hd

end

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Bound i (reserve i (dims (atRoot i))) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := FreshLabels.pair dims hd hl P
  refine ⟨_,negligible_ofReal_add AffineRelations.small he,?_⟩
  filter_upwards [h] with i hi
  exact finite i hi

/-! ## A signed comparison with a uniform shift from the chosen class -/

section

structure Plan (k : ℕ) where
  Label : Type
  finite : Fintype Label
  p : Bits (dimension k) → Label → ℝ
  b : Label → ℝ
  classes : Label → Set (Bits (dimension k))

attribute [local instance] Plan.finite

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "H" C:arg => group k C (StoredParity.signal (native k) (publicSamples k))

def Valid (r : ℕ) (X : Plan k) :=
  Kernel k r X.p X.b ∧ Covers k X.p X.classes

noncomputable def changed (C : Set Ks) (D : offer) (s : Ks) :=
  𝔼 v : H C, adj D s (sig s + v.val)

noncomputable def movement (X : Plan k) (D : offer) :=
  |𝔼 s, (fix D s s - ∑ a, X.p s a * changed k (X.classes a) D s)|

theorem single_bound (C : Set Ks) (D : offer) (s : Ks) :
    |changed k C D s - fix D s (blank k)| ≤ single k C D s 0 := by
  unfold changed single
  simp only [add_zero]
  conv_lhs => arg 1; rhs; rw [← Fintype.expect_const (ι := ↥(H C)) (fix D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem close {r : ℕ} (X : Plan k) (h : Valid k r X) (D : offer) :
    |adv D - movement k X D| ≤ error k X.p X.classes (fun _ ↦ D) (fun _ ↦ 0) := by
  rw [advantage_eq,movement]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← one_mul (fix D s (blank k)),← h.1.normalized s,Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  have ha := h.1.nonneg s a
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (single_bound k _ _ _) ha

end

theorem circular_iff (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (X : ∀ i, Plan i)
    (hx : ∀ᶠ i in atTop, Valid i (reserve i (dims (atRoot i))) (X i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (X i) (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨γ,hγ,hh⟩ := security dims hd hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) hγ)
    filter_upwards [hh,hx] with i hi hv
    apply ENNReal.ofReal_le_ofReal
    have hu := (close i (X i) hv (D i)).trans
      (hi _ _ _ _ _ _ hv.1 hv.2 (fun _ ↦ hD i))
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end

end FormalProof4FHE.LWE.GSWOneCircular.RelationNoise
