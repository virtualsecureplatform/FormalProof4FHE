import FormalProof4FHE.LWE.GSWOneCircularBlockDiagonalTable

/-! # Choosing secret blocks with arbitrary nonnegative weights -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockDiagonal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FreeSet (aux)
open NativeTag (OnMasks)
open NativeBlock (Price)
open HintRank (dimensionOf)

/-! ## Weighted blocks selected from the response base -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)
local notation "Plan" => Affine.Body k → Finset (Fin (dimension k)) → ℝ
local notation "feeAt" F:arg T:arg b:arg => (HintRank.dimensionOf (table k F T b):ℝ)

/-- The block and its weight may depend on the entire base b. -/
def Valid (D : ℕ) (u : Plan) :=
  ∀ b T, 0 ≤ u b T ∧ (u b T ≠ 0 → D ≤ T.card)

noncomputable def mass (u : Plan) (y : Y) (s : Ks) :=
  ∑ T, u (y - part T s) T

noncomputable def missing (u : Plan) :=
  𝔼 y, 𝔼 s, max (1 - mass k u y s) 0

noncomputable def price (F : offer) (u : Plan) :=
  𝔼 b, ∑ T, u b T * (1 + feeAt F T b)

noncomputable def target (F : offer) := 𝔼 y, 𝔼 s, |bias k F y s|

theorem shifted (F : offer) (u : Plan) :
    (𝔼 y, 𝔼 s, mass k u y s * |bias k F y s|) =
      𝔼 b, ∑ T, u b T * 𝔼 s, |bias k F (b+part T s) s| := by
  simp only [mass,Finset.sum_mul,Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (part T s)) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right]

theorem capture (F : offer) (u : Plan) :
    target k F ≤ missing k u +
      𝔼 b, ∑ T, u b T * 𝔼 s, |bias k F (b+part T s) s| := by
  rw [← shifted,missing,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← sub_le_iff_le_add,← one_sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
    (mul_le_of_le_one_right (le_max_right _ _) (unit k F y s))

theorem bound {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) (u : Plan) (hu : Valid k D u) :
    target k F ≤ missing k u + price k F u * (toll + pay δ) := by
  refine (capture k F u).trans (add_le_add le_rfl ?_)
  rw [price,Finset.expect_mul]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases h : u b T = 0
  · simp only [h,zero_mul,le_refl]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((estimate k P hp hδ F hf T ((hu b T).2 h) b).trans ?_)
    (hu b T).1
  have ht : 0 ≤ toll := by unfold IntervalBits.loss Reduction.loss; positivity
  rw [add_mul,one_mul,mul_add,add_assoc]
  gcongr
  exact (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht)).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hδ))

end

/-! ## Both branches of the stored comparison -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)
local notation "Plan" => Affine.Body k → Finset (Fin (dimension k)) → ℝ

theorem real_le (F : offer) :
    IntervalDepth.total k µ F sig ≤ target k F := by
  rw [target,Finset.expect_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  · rename_i h
    rw [ResponseQuantile.average k F s _ h]
    refine (Finset.abs_expect_le _ _).trans (le_of_eq ?_)
    refine Fintype.expect_equiv (Equiv.addRight (sig s)) _ _ fun b ↦ ?_
    simp only [bias,Equiv.coe_addRight,add_sub_cancel_right]
  exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

theorem zero_le {D : ℕ} (hd : D ≤ N) (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) :
    IntervalDepth.total k µ F (fun _ ↦ 0) ≤ pay δ := by
  refine IntervalDepth.mean k µ P hp hδ F hf _ (fun _ ↦ Equiv.refl _) fun b ↦ ?_
  refine ⟨Finset.univ,by simpa using hd,Unit,inferInstance,by simp,fun _ ↦ (),
    fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ b,?_⟩
  intro s
  simp

theorem finite {D : ℕ} (hd : D ≤ N) (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) (u : Plan) (hu : Valid k D u)
    {r : ℕ} (hr : price k F u ≤ r) :
    (adv) F ≤ missing k u + (r:ℝ) * (toll + pay δ) + pay δ := by
  refine (IntervalDepth.comparison k µ F).trans (add_le_add
    ((real_le k F).trans ((bound k P hp hδ F hf u hu).trans ?_)) (zero_le k hd P hp hδ F hf))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr
    (by unfold IntervalBits.loss Reduction.loss; positivity))

end

/-! ## An average rank bound over all bases and blocks -/

section

theorem priced {D : ℕ → ℕ} (hd : ∀ᶠ i in atTop, D i ≤ dimension i)
    (hp : IntervalDepth.Priced D)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (u : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → ℝ)
    (hu : ∀ᶠ i in atTop, Valid i (D i) (u i))
    (hr : ∀ᶠ i in atTop, price i (F i) (u i) ≤ Q.eval i)
    (hn : negligible (fun i ↦ ENNReal.ofReal (missing i (u i)))) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,he,hc⟩ := hp (queryPoly (NativeFixedBody.budget P)) 1
  have hh : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*(δ i))) := by
    simpa only [size_eq] using scaled size he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hn (scaled Q (negligible_ofReal_add ActiveProducts.loss_small hh))) hh)
  filter_upwards [hd,hc,hf,hu,hr] with i hi hc' hf' hu' hr'
  rw [Polynomial.eval_one] at hc'
  exact ENNReal.ofReal_le_ofReal (finite i hi P hc'.2 hc'.1 (F i) hf' (u i) hu' hr')

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (u : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → ℝ)
    (hu : ∀ᶠ i in atTop, Valid i (aux i) (u i))
    (hr : ∀ᶠ i in atTop, price i (F i) (u i) ≤ Q.eval i)
    (hn : negligible (fun i ↦ ENNReal.ofReal (missing i (u i)))) :
    DigitSlice.Secure noise F :=
  priced (Eventually.of_forall IntervalTriangle.room) (OuterBlock.regular hl) P Q F hf u hu hr hn

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Plan" => Affine.Body k → Finset (Fin (dimension k)) → ℝ

noncomputable def maskPrice (F : offer) (u : Plan) :=
  𝔼 b, ∑ T, u b T * (1 + (dimensionOf (masks k F T b) : ℝ))

theorem cost_le {D : ℕ} (F : offer) {u : Plan} (hu : Valid k D u) :
    price k F u ≤ maskPrice k F u := by
  refine Finset.expect_le_expect fun b _ ↦ Finset.sum_le_sum fun T _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr (rank k F T b))) (hu b T).1

end

theorem by_masks (hl : OuterLWE.Secure FreeSet.index aux)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (u : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → ℝ)
    (hu : ∀ᶠ i in atTop, Valid i (aux i) (u i))
    (hr : ∀ᶠ i in atTop, maskPrice i (F i) (u i) ≤ Q.eval i)
    (hn : negligible (fun i ↦ ENNReal.ofReal (missing i (u i)))) :
    DigitSlice.Secure noise F := by
  refine secure hl P Q F hf u hu ?_ hn
  filter_upwards [hu,hr] with i hi h
  exact (cost_le i _ hi).trans h

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockDiagonal
