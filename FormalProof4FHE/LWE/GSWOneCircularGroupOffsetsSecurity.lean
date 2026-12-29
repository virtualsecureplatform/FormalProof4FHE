import FormalProof4FHE.LWE.GSWOneCircularGroupOffsetsUniform

/-! # Comparing all layouts with the unmodified stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open Transversal (pick)
open IntervalDepth (observe)
open NativeParity (offset)

/-! ## The stored score with a general linear adjustment in the selected positions -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "halfN" => SparseSigns.half k
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

noncomputable def reaction (F : offer) (v : Y) :=
  SecretFilter.translated k F (0,v) - score fair F

noncomputable def clique (e : Layout) (x : Select) : Y :=
  -ActiveProducts.correction k (pick e x)

theorem labeled {b : ℕ} {δ : ℝ} (hu : Bound k b δ) (e : Layout)
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ K^halfN)
    (signs : (Select) → Ks) (tag : (Select) → J) (u : J → Member) (z : J → Y)
    (F : J → offer) (hf : ∀ j, Mixture wire (F j) b) :
    (𝔼 x : Select, |reaction k (F (tag x)) (IntervalOrder.change k (pick e x) (signs x) +
      (z (tag x) + ∑ i, u (tag x) i (x i)))|) ≤ δ := by
  refine le_trans ?_ (hu e hj (fun _ ↦ signs) (fun _ ↦ tag) (fun _ ↦ u)
    (fun _ ↦ z) (fun _ ↦ F) (fun _ ↦ hf))
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [reaction,SecretFilter.translated_eq]
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair (F (tag x))),
    ← Finset.expect_sub_distrib]
  simpa only [SparseSigns.high,offset,vecMul_zero,sub_zero,add_assoc] using
    (Finset.abs_expect_le Finset.univ (fun s ↦
      observe k µ (F (tag x)) s (sig s + IntervalOrder.change k (pick e x) (signs x) +
        (z (tag x) + ∑ i, u (tag x) i (x i))) - score fair (F (tag x))))

theorem mean {b : ℕ} {δ : ℝ} (hu : Bound k b δ) (e : Layout)
    (F : offer) (hf : Mixture wire F b) (u : Member) (z : Y) :
    (𝔼 x : Select, |reaction k F (clique k e x + (z + ∑ i, u i (x i)))|) ≤ δ := by
  have hj : Fintype.card Unit ≤ K^halfN := by
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by omega)
  simpa only [clique,SparseSigns.positive] using
    labeled k hu e hj (fun _ _ ↦ true) (fun _ ↦ ()) (fun _ ↦ u) (fun _ ↦ z)
      (fun _ ↦ F) (fun _ ↦ hf)

theorem base (F : offer) : reaction k F 0 = score realView F - score fair F := by
  exact congrArg (fun r ↦ r - score fair F) (SecretFilter.plain k F)

end

/-! ## A comparison with the genuine stored key on any layout -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Select" => Fin (FreeSet.amount k) → Fin ((2*(k+1)^4))
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

noncomputable def difference (F : offer) (e : Layout) (u : Member) (z : Y) :=
  𝔼 x : Select, |reaction k F 0 - reaction k F (clique k e x + (z + ∑ i, u i (x i)))|

theorem compare {b : ℕ} {δ : ℝ} (hu : Bound k b δ) (F : offer) (hf : Mixture wire F b)
    (e : Layout) (u : Member) (z : Y) :
    |(adv) F - difference k F e u z| ≤ IntervalTriangle.baseline k F + δ := by
  have h0 : |(adv) F - abs (reaction k F 0)| ≤ IntervalTriangle.baseline k F := by
    rw [base,advantage,score,score]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact le_rfl
  refine (abs_sub_le _ _ _).trans (add_le_add h0 (le_trans ?_ (mean k hu e F hf u z)))
  let _ : Nonempty (Select) := ⟨fun _ ↦ ⟨0,by positivity⟩⟩
  unfold difference
  conv_lhs => rw [← Finset.expect_const (ι := Select) Finset.univ_nonempty |reaction k F 0|,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_cancel])

def Copies (F : offer) (b : ℕ) (η : ℝ) :=
  ∃ (e : Layout) (u : Member) (z : Y) (S : Finset (Select)),
    Fintype.card (Select) ≤ b*S.card ∧
      ∀ x ∈ S, |reaction k F 0| ≤ η + |reaction k F (clique k e x + (z + ∑ i, u i (x i)))|

theorem retained {b r : ℕ} {δ η : ℝ} (hu : Bound k b δ) (F : offer)
    (hf : Mixture wire F b) (hs : Copies k F r η) :
    |reaction k F 0| ≤ η + (r:ℝ) * δ := by
  obtain ⟨e,u,z,S,hs,hv⟩ := hs
  have ne : Nonempty (Select) := ⟨fun _ ↦ ⟨0,by positivity⟩⟩
  let f (x : Select) := |reaction k F (clique k e x + (z + ∑ i, u i (x i)))|
  have hf' (x : Select) : 0 ≤ f x := abs_nonneg _
  have hmean : (𝔼 x, f x) ≤ δ := mean k hu e F hf u z
  let v := max (|reaction k F 0| - η) 0
  have he : (S.card:ℝ) * v ≤ ∑ x, f x := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ ↦ hf' x))
    intro x hx
    exact max_le (sub_le_iff_le_add'.mpr (hv x hx)) (hf' x)
  apply sub_le_iff_le_add'.mp
  refine le_trans (le_max_left _ 0) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _))
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,← mul_div_assoc]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have hh : (Fintype.card (Select):ℝ) ≤ (r:ℝ)*S.card := by exact_mod_cast hs
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hh (le_max_right _ _)).trans
    ((mul_assoc _ _ v).le.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

end

/-! ## Security of stored tests from the group comparison -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "Layout" => Fin (FreeSet.amount k) × Fin ((2*(k+1)^4)) ↪ Fin (dimension k)
local notation "Member" => Fin (FreeSet.amount k) → Fin (2*(k+1)^4) → Affine.Body k

def Stable (F : offer) (δ : ℝ) := ∀ (e : Layout) (u : Member) (z : Y), difference k F e u z ≤ δ

theorem transfer (F : offer) :
    (adv) F ≤ |reaction k F 0| + IntervalTriangle.baseline k F := by
  rw [base]
  unfold IntervalTriangle.baseline
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (Q : Polynomial ℕ) {η : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (hs : ∀ᶠ i in atTop, Copies i (F i) (Q.eval i) (η i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,hd,hu⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add he (scaled Q (f := δ) hd)) (IntervalTriangle.zero_private hl P F hf))
  filter_upwards [FreeSet.ready,hs] with i hi h
  exact ENNReal.ofReal_le_ofReal ((transfer i (F i)).trans
    (add_le_add (retained i (hu i hi) _ (hf i) h) le_rfl))

theorem comparison (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ ∃ η : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (η i)) ∧
      ∀ᶠ i in atTop, Stable i (F i) (η i) := by
  obtain ⟨δ,hd,hu⟩ := uniform hl P
  have hb := negligible_ofReal_add (IntervalTriangle.zero_private hl P F hf) hd
  constructor
  · intro hs
    unfold DigitSlice.Secure at hs
    refine ⟨_,negligible_ofReal_add hs hb,?_⟩
    filter_upwards [FreeSet.ready] with i hi
    intro e u z
    have he := (abs_le.mp (compare i (hu i hi) _ (hf i) e u z)).1
    linarith
  rintro ⟨η,he,hs⟩
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he hb)
  filter_upwards [FreeSet.ready,hs] with i hi h
  obtain ⟨e⟩ := layout i hi
  have hx := (abs_le.mp (compare i (hu i hi) _ (hf i) e 0 0)).2
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add'.mp hx).trans (add_le_add (h e 0 0) le_rfl))

theorem full_iff (hl : OuterLWE.Secure FreeSet.index aux) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      ∃ η : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (η i)) ∧
        ∀ᶠ i in atTop, Stable i (F i) (η i) :=
  ⟨fun hs P F hf ↦ (comparison hl P F hf).mp (hs P F hf),
    fun hs P F hf ↦ (comparison hl P F hf).mpr (hs P F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.GroupOffsets
