import FormalProof4FHE.LWE.GSWOneCircularClassRankWeighted

/-! # Group comparisons charged to the collision probability of each class -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ClassRank

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

open BoundedMoment
open FreshEntropy (Source reserve)
open SourceRank (Close averaged replacement draw any_shift)
open RelativeMask (Approx localTest)
open RowResponse (difference)

/-! ## One secret source with a common response group -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "obs" => HelperEntropy.Observation k
local notation "draws" => BinaryAux.draw k
local notation "Mass" => Bits (dimension k) → ℝ

variable {G : Type} [AddCommGroup G] [Fintype G] {D : ViewObserver k}
  {r η ε : ℝ} {d : ℕ}

def Energy (H : G →+ Y) (D : offer) (r η : ℝ) :=
  ∀ (X : obs) (u v : Ks → G), ∃ b : Ks → ℝ, (∑ s, b s ^ 2) ≤ r ∧
    ∀ s, |difference (localTest k H D X) u v s| ≤ η + |b s|

theorem of_approx {t : ℕ} {H : G →+ Y} (h : Approx k H D t η) :
    Energy k H D (4 * ((t+1:ℕ):ℝ)) (η+η) :=
  fun X ↦ any_shift _ (h X) (RelativeMask.bound k H D X)

noncomputable def bill (d : ℕ) (μ : Mass) (r : ℝ) :=
  Real.sqrt (((∑ s, μ s ^ 2) * r) * (((N+1)^d:ℕ):ℝ))

theorem model (d : ℕ) (H : G →+ Y) (h : Energy k H D r η)
    (μ : Mass) (hμ : ∀ s, 0 ≤ μ s) (z : obs) (u v : Ks → G) :
    (∑ s, μ s * |averaged k d H D s z (u s) - averaged k d H D s z (v s)|) ≤
      (∑ s, μ s) * η + bill k d μ r := by
  simp_rw [draw,← SquaredBias.expectation_sub]
  refine FreshEntropy.convex μ hμ (draws d)
    (fun X s ↦ difference (localTest k H D (X s+z)) u v s) ?_
  intro X hX
  obtain ⟨a,f,ha⟩ := BinaryAux.draw_short k d X hX
  simp only [ha]
  have hh := approximate μ hμ a (fun i ↦ difference (localTest k H D (f i+z)) u v)
    (fun i ↦ h (f i+z) u v)
  rw [BinaryAux.image_card] at hh
  exact hh

noncomputable def distance (H : G →+ Y) (D : offer) (μ : Mass)
    (z : obs) (u v : Ks → G) :=
  ∑ s, μ s * |score (translated k s (z+(0,H (u s)))) D -
      score (translated k s (z+(0,H (v s)))) D|

omit [Fintype G] in
theorem nonnegative (H : G →+ Y) (D : offer) (μ : Mass)
    (hμ : ∀ s, 0 ≤ μ s) (z : obs) (u v : Ks → G) :
    0 ≤ distance k H D μ z u v :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s) (abs_nonneg _)

theorem single (H : G →+ Y) (hc : Close k d D ε) (h : Energy k H D r η)
    (μ : Mass) (hμ : ∀ s, 0 ≤ μ s) (z : obs) (u v : Ks → G) :
    distance k H D μ z u v ≤ (∑ s, μ s) * (ε+ε+η) + bill k d μ r := by
  rw [mul_add,add_assoc]
  exact replace_sum μ hμ _ _ _ _ (fun s ↦ replacement k d H D hc s z (u s))
    (fun s ↦ replacement k d H D hc s z (v s)) (model k d H h μ hμ z u v)

end

/-! ## A joint collision and energy allowance across different groups -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "obs" => HelperEntropy.Observation k
local notation "half" => (1/2:ℝ)^k

variable {J : Type} [Fintype J] {μ : J → Bits (dimension k) → ℝ}
    {b r : J → ℝ} {d : ℕ}

theorem pooled (hs : Source k μ b) (hr : ∀ a, 0 ≤ r a)
    (hb : (∑ a, b a * r a) ≤ (1/2:ℝ)^reserve k d) :
    (∑ a, bill k d (μ a) (r a)) ≤ half := by
  refine le_trans ?_ (FreshEntropy.pay k d (fun a ↦ b a * r a) hb)
  refine FreshEntropy.sum_root (fun a ↦ ∑ s, μ a s)
    (fun a ↦ (∑ s, μ a s ^ 2) * r a) _ _
    (fun a ↦ Finset.sum_nonneg fun s _ ↦ hs.nonneg a s)
    (fun a ↦ mul_nonneg (hs.positive a) (hr a)) (by positivity) hs.normalized ?_
  intro a
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs.collision a) (hr a)

theorem combine (hs : Source k μ b) (hr : ∀ a, 0 ≤ r a)
    (hb : (∑ a, b a * r a) ≤ (1/2:ℝ)^reserve k d)
    (f : J → ℝ) (δ : ℝ)
    (h : ∀ a, f a ≤ (∑ s, μ a s) * δ + bill k d (μ a) (r a)) :
    (∑ a, f a) ≤ δ + half := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ h a).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hs.normalized,one_mul]
  exact add_le_add le_rfl (pooled k hs hr hb)

theorem joint {ε η : ℝ} (hs : Source k μ b) (hr : ∀ a, 0 ≤ r a)
    (hb : (∑ a, b a * r a) ≤ (1/2:ℝ)^reserve k d)
    (G : J → Type) [∀ a, AddCommGroup (G a)] [∀ a, Fintype (G a)]
    (H : ∀ a, G a →+ Y) (D : J → offer) (z : J → obs)
    (u v : ∀ a, Ks → G a) (hc : ∀ a, Close k d (D a) ε)
    (he : ∀ a, Energy k (H a) (D a) (r a) η) :
    (∑ a, distance k (H a) (D a) (μ a) (z a) (u a) (v a)) ≤ ε+ε+η + half :=
  combine k hs hr hb _ _ fun a ↦
    single k (H a) (hc a) (he a) (μ a) (hs.nonneg a) (z a) (u a) (v a)

end

end FormalProof4FHE.LWE.GSWOneCircular.ClassRank
