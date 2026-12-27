import FormalProof4FHE.LWE.GSWOneCircularClassRankBounds

/-! # Security for arbitrary response shifts within the class bounds -/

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

/-! ## Moving an arbitrary signal into the subgroup of its integer relations -/

section

open AffineRelations (group proxy fee)
section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k
local notation "Mass" => Bits (dimension k) → ℝ

abbrev Directions (y : Ks → Y) (C : Set Ks) := ↥(group k C y)

noncomputable def includeShift (y : Ks → Y) (C : Set Ks) : Directions k y C →+ Y :=
  (group k C y).subtype.toAddMonoidHom

theorem simulate (y : Ks → Y) (C : Set Ks) :
    ∃ (z : obs) (u : Ks → Directions k y C), ∀ s ∈ C, ∀ D : offer,
      |adj D s (y s) - score (translated k s (z+(0,includeShift k y C (u s)))) D| ≤ fee k := by
  obtain ⟨A,b,h⟩ := proxy k C y
  have hh (s : Ks) : ∃ w : Directions k y C, s ∈ C → ∀ D : offer,
      |adj D s (y s) - score (translated k s ((-A,b)+(0,includeShift k y C w))) D| ≤ fee k := by
    by_cases hs : s ∈ C
    · obtain ⟨v,hv,hv'⟩ := h s hs
      refine ⟨⟨-v,Submodule.neg_mem _ hv⟩,fun _ D ↦ ?_⟩
      have hu := hv' D (-v)
      rw [add_neg_cancel_right] at hu
      rw [Prod.mk_add_mk,add_zero]
      exact hu
    exact ⟨0,fun hn ↦ (hs hn).elim⟩
  choose u hu using hh
  exact ⟨(-A,b),u,hu⟩

theorem three (a b c d e : ℝ) (h : |a-b| ≤ e) :
    |a-d| ≤ e + |b-c| + |c-d| := by
  exact (abs_sub_le a c d).trans (add_le_add
    ((abs_sub_le a b c).trans (add_le_add h le_rfl)) le_rfl)

local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

noncomputable def gap (D : offer) (y : Ks → Y) (μ : Mass) :=
  ∑ s, μ s * |adj D s (y s) - score fair D|

noncomputable def base (D : offer) (z : obs) (μ : Mass) :=
  ∑ s, μ s * |score (translated k s z) D - score fair D|

theorem lift (C : Set Ks) (y : Ks → Y) (μ : Mass)
    (hμ : ∀ s, 0 ≤ μ s) (hs : ∀ s, 0 < μ s → s ∈ C) (D : offer) :
    ∃ (z : obs) (u : Ks → Directions k y C),
      gap k D y μ ≤ (∑ s, μ s) * fee k +
        distance k (includeShift k y C) D μ z u 0 + base k D z μ := by
  obtain ⟨z,u,h⟩ := simulate k y C
  refine ⟨z,u,?_⟩
  simp only [gap,distance,base,Pi.zero_apply,map_zero,Prod.mk_zero_zero,add_zero]
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rcases (hμ s).eq_or_lt with he|ha
  · simp [← he]
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (three _ _ _ _ _ (h s (hs s ha) D)) ha.le

end

end

/-! ## Simultaneous collision and response bounds for the fresh law -/

section

open AffineRelations (fee)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "half" => (1/2:ℝ)^k
local notation "Mass" => Bits (dimension k) → ℝ

variable {J : Type} [Fintype J] {μ : J → Bits (dimension k) → ℝ}
    {b r : J → ℝ} {d : ℕ}

def Fits (d : ℕ) (μ : J → Mass) (b r : J → ℝ) :=
  Source k μ b ∧ (∀ a, 0 ≤ r a) ∧
    (∑ a, b a) ≤ (1/2:ℝ)^reserve k d ∧ (∑ a, b a * r a) ≤ (1/2:ℝ)^reserve k d

theorem batch (hs : Source k μ b) (hr : ∀ a, 1 ≤ r a)
    (hb : (∑ a, b a * r a) ≤ (1/2:ℝ)^reserve k d) : Fits k d μ b r :=
  ⟨hs,fun a ↦ zero_le_one.trans (hr a),(Finset.sum_le_sum fun a _ ↦
    le_mul_of_one_le_right (hs.positive a) (hr a)).trans hb,hb⟩

theorem finite {ε δ η : ℝ} (hf : Fits k d μ b r)
    (C : J → Set Ks) (y : J → Ks → Y) (D : J → offer)
    (hs : ∀ a s, 0 < μ a s → s ∈ C a)
    (hc : ∀ a, Close k d (D a) ε)
    (he : ∀ a, Energy k (includeShift k (y a) (C a)) (D a) (r a) η)
    (ht : ∀ z, FreshEntropy.error k μ D z ≤ δ) :
    (∑ a, gap k (D a) (y a) (μ a)) ≤ (fee k + (ε+ε+half) + δ) + η := by
  obtain ⟨hμ,hr,_,hb⟩ := hf
  choose z u hz using fun a ↦ lift k (C a) (y a) (μ a) (hμ.nonneg a) (hs a) (D a)
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hz a).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hμ.normalized,one_mul]
  have hh := joint k hμ hr hb (fun a ↦ Directions k (y a) (C a))
    (fun a ↦ includeShift k (y a) (C a)) D z u (fun _ ↦ 0) hc he
  refine le_trans (add_le_add (add_le_add le_rfl hh) (ht z)) ?_
  exact le_of_eq (by ring)

def Secure (d g : ℕ) (ε : ℝ) :=
  ∀ (J : Type) [Fintype J] (μ : J → Mass) (b r : J → ℝ) (η : ℝ)
    (C : J → Set Ks) (y : J → Ks → Y) (D : J → offer),
    Fits k d μ b r → (∀ a s, 0 < μ a s → s ∈ C a) →
    (∀ a, Mixture wire (D a) g) →
    (∀ a, Energy k (includeShift k (y a) (C a)) (D a) (r a) η) →
      (∑ a, gap k (D a) (y a) (μ a)) ≤ ε + η

end

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, Secure i (dims (atRoot i)) (P.eval i) (γ i) := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer dims hd hl P
  obtain ⟨δ,hδ,ht⟩ := FreshEntropy.advice dims hd hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add AffineRelations.small
    (negligible_ofReal_add (negligible_ofReal_add he he)
      DiscreteGaussianTail.half_pow_negligible)) hδ,?_⟩
  filter_upwards [h,ht] with i hi hs
  intro J hJ μ b r η C y D hf hC hD hh
  exact finite i hf C y D hC (fun a ↦ hi (D a) (hD a)) hh
    (fun z ↦ hs J μ b D z hf.1 hf.2.2.1 hD)

end

end FormalProof4FHE.LWE.GSWOneCircular.ClassRank
