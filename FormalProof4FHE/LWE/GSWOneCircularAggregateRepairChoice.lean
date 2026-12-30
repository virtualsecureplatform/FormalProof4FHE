import FormalProof4FHE.LWE.GSWOneCircularIncidentRepairSecurity

/-! # A polynomial list of prescribed translations with an adaptive choice -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AggregateRepair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (low)
open FreeSet (aux)

open SeedEnvelope (original)

open IntervalOrdinary (ordinary)

open SeedTransform (Maps Built Admissible Same)

open SeedRepair (Often)

open IncidentRepair (Labels Visible)

open SeedRepair (hits Events)
open IncidentRepair (Partial)

/-! ## One fixed choice of aggregate values suffices -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k

variable {J : Type} [Fintype J] [Nonempty J]

theorem choose_one (S : J → Tr → Prop) :
    ∃ j, hits k (fun X ↦ ∃ i, S i X) ≤ (Fintype.card J : ℝ) * hits k (S j) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ hits k (S i))
    Finset.univ_nonempty
  have hsum : (∑ i, hits k (S i)) ≤ (Fintype.card J : ℝ) * hits k (S j) := by
    simpa using Finset.sum_le_sum hj
  refine ⟨j,le_trans ?_ hsum⟩
  let f (i : J) (X : Tr) : ℝ := if S i X then 1 else 0
  have hh : (∑ i, hits k (S i)) = expectation (ordinary k) (fun X ↦ ∑ i, f i X) := by
    simp only [hits,expectation,f,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hh]
  refine UniversalShuffle.integrate _ fun X ↦ ?_
  have hf : ∀ i ∈ (Finset.univ : Finset J), 0 ≤ f i X := by
    intro i _
    unfold f
    split <;> norm_num
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    simpa only [f,ite_eq_left hi] using Finset.single_le_sum hf (Finset.mem_univ i)
  exact Finset.sum_nonneg hf

end

section

variable {T : ℕ → Type} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
variable (S : ∀ i, T i → IntervalTriangle.Table i → Prop)

theorem pick {C : Polynomial ℕ} (hc : ∀ᶠ i in atTop, Fintype.card (T i) ≤ C.eval i)
    (ho : Often (fun i X ↦ ∃ j, S i j X)) :
    ∃ j : ∀ i, T i, Often (fun i ↦ S i (j i)) := by
  choose j hj using fun i ↦ choose_one i (S i)
  obtain ⟨D,hD⟩ := ho
  refine ⟨j,D*C,?_⟩
  filter_upwards [hc,hD] with i hi hd
  rw [Polynomial.eval_mul,Nat.cast_mul,mul_assoc]
  have hn : 0 ≤ hits i (S i (j i)) := by
    unfold hits expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp; split <;> norm_num)
  exact hd.trans (mul_le_mul_of_nonneg_left ((hj i).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi) hn)) (Nat.cast_nonneg _))

end

/-! ## Preserving the seed guarantees under arbitrary fixed translations -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "reduce₀" => NativeTriangle.low (IntervalTriangle.small_split k)
local notation "W" => IntervalTriangle.signals k

open SeedTransform (Masks Joint)

def moveBy (Z : Tr → Tr) (Y : Tr) : Tr → Tr := fun X ↦ Z X + Y

theorem low {Z : Tr → Tr} (hs : Masks k Z ∧ Joint k Z) (Y : Tr) :
    Masks k (moveBy k Z Y) ∧ Joint k (moveBy k Z Y) := by
  obtain ⟨⟨J,hJ,e,u,hc,he⟩,⟨T,hT,f,q,hb,hf⟩⟩ := hs
  have ha (A D : As) (h : Same k A D) : Same k (A + Y.1) (D + Y.1) := by
    intro i j
    rw [Matrix.add_apply,Matrix.add_apply,map_add,map_add,h]
  refine ⟨⟨J,hJ,fun j ↦ (e j).trans (Equiv.addRight Y.1),u,hc,
    fun X ↦ ha _ _ (he X)⟩,⟨T,hT,fun j ↦ (f j).trans (Equiv.addRight Y),q,hb,fun X ↦
      ⟨ha _ _ (hf X).1,fun j ↦ ?_⟩⟩⟩
  change reduce₀ ((Z X).2 j + Y.2 j) = reduce₀ ((f (q X) X).2 j + Y.2 j)
  rw [map_add,map_add,(hf X).2]

theorem built (P : Polynomial ℕ) {Z : Tr → Tr} (hz : Builds W (pull Z W) (P.eval k))
    (Y : Tr) : Builds W (pull (moveBy k Z Y) W) ((FirstMask.budget P).eval k) := by
  have he : pull (moveBy k Z Y) W = pull Z (pull (fun X ↦ X + Y) W) := by
    unfold pull
    rw [Set.image_image]
    rfl
  rw [he]
  have hq := (bundle (FirstMask.plus_size Y)).subst Z
  refine (hz.series hq).budget (le_trans ?_ (FirstMask.bound k P))
  unfold FirstMask.gates FirstMask.price
  omega

end

/-! ## Translation lists with the original seed budget -/

section

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
variable (Z : Maps) (L : Labels) (T : ∀ i, J i → IntervalTriangle.Table i)

def Works (z : ℕ) : Events := fun i X ↦ ∃ j,
  Partial i z (moveBy i (Z i) (T i j)) (L i) X

theorem menu (hl : OuterLWE.Secure FreeSet.index aux)
    (ha : Admissible Z) {P Q : Polynomial ℕ} (hb : Built Z P) (hv : Visible L Q)
    {C : Polynomial ℕ} (hc : ∀ᶠ i in atTop, Fintype.card (J i) ≤ C.eval i)
    {z : ℕ} (ho : Often (Works Z L T z)) :
    Operational.Reusable noise ∧ Full := by
  obtain ⟨j,hj⟩ := pick (fun i v ↦ Partial i z (moveBy i (Z i) (T i v)) (L i)) hc ho
  refine IncidentRepair.family (fun i ↦ moveBy i (Z i) (T i (j i))) L hl ?_
    (P := FirstMask.budget P) (fun i ↦ built i P (hb i) _) hv hj
  exact ha.mono fun i hi ↦ low i hi _

end

end FormalProof4FHE.LWE.GSWOneCircular.AggregateRepair
