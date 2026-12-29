import FormalProof4FHE.LWE.GSWOneCircularBlockExpansionBound

/-! # Security for approximate sums and exact stable components -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockExpansion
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
open NativeSketch (centered)
open NativeTag (OnMasks)

/-! ## Security for approximate expansions over changing sets -/

section

theorem priced {D : ℕ → ℕ} (hd : ∀ᶠ i in atTop, D i ≤ dimension i)
    (hp : IntervalDepth.Priced D)
    (P U Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (u : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → ℝ)
    (f : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → PlantedMasks.Mask i → ℝ)
    (hu : ∀ᶠ i in atTop, Valid i (D i) U (u i) (f i))
    (hv : ∀ᶠ i in atTop, volume i (u i) ≤ Q.eval i)
    (a : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (ha : ∀ᶠ i in atTop, ∀ y s, 0 ≤ a i y s)
    (hc : ∀ᶠ i in atTop, ∀ y s, Fits i (F i) (u i) (f i) y s (a i y s))
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 y, 𝔼 s, a i y s))) :
    DigitSlice.Secure noise F := by
  obtain ⟨δ,he,hu'⟩ := hp (queryPoly (NativeFixedBody.budget U)) 1
  obtain ⟨ε,he',hf'⟩ := hp (queryPoly (NativeFixedBody.budget P)) 1
  have hh : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ) * δ i)) := by
    simpa only [size_eq] using scaled size he
  have hz : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ) * ε i)) := by
    simpa only [size_eq] using scaled size he'
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hn (scaled Q (negligible_ofReal_add ActiveProducts.loss_small hh))) hz)
  filter_upwards [hd,hf,hu,hv,ha,hc,hu',hf'] with i hi hiF hiu hiv hia hic hU hP
  rw [Polynomial.eval_one] at hU hP
  exact ENNReal.ofReal_le_ofReal ((IntervalDepth.comparison i (noise i) (F i)).trans
    (add_le_add ((BlockDiagonal.real_le i (F i)).trans
      (compare i U hU.2 hU.1 (F i) (u i) (f i) hiu hiv (a i) hia hic))
     (BlockDiagonal.zero_le i hi P hP.2 hP.1 (F i) hiF)))

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P U Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (u : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → ℝ)
    (f : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → PlantedMasks.Mask i → ℝ)
    (hu : ∀ᶠ i in atTop, Valid i (aux i) U (u i) (f i))
    (hv : ∀ᶠ i in atTop, volume i (u i) ≤ Q.eval i)
    (a : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (ha : ∀ᶠ i in atTop, ∀ y s, 0 ≤ a i y s)
    (hc : ∀ᶠ i in atTop, ∀ y s, Fits i (F i) (u i) (f i) y s (a i y s))
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 y, 𝔼 s, a i y s))) :
    DigitSlice.Secure noise F :=
  priced (Eventually.of_forall IntervalTriangle.room) (OuterBlock.regular hl) P U Q F hf u f hu hv a ha hc hn

end

/-! ## Stable sums with average support bounds -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "Series" => Affine.Body k → Finset (Fin (dimension k)) → PlantedMasks.Mask k → ℝ
local notation "takeAt" f:arg x:arg T:arg s:arg =>
  f (x - IntervalBits.high k T (width (FreeSet.index k)) s) T

def Split (F : offer) (f : Series) :=
  (∀ y X, centered k F y X = ∑ T, f y T X) ∧
    ∀ b T s, f (b + part T s) T = f b T

noncomputable def active (f : Series) (b : Y) : Finset Rows :=
  Finset.univ.filter fun T ↦ f b T ≠ 0

noncomputable def rate (f : Series) (b : Y) (T : Rows) : ℝ := if f b T = 0 then 0 else 1

theorem rate_nonneg (f : Series) (b : Y) (T : Rows) : 0 ≤ rate k f b T := by
  unfold rate
  split <;> norm_num

theorem count_rate (f : Series) :
    volume k (rate k f) = 𝔼 b, ((active k f b).card : ℝ) := by
  unfold volume
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  simp only [rate, active, ← Finset.sum_boole, ite_not]

theorem fits_of_split {F : offer} {f : Series} (h : Split k F f) (y : Y) (s : Ks) :
    Fits k F (rate k f) f y s 0 := by
  refine ⟨fun T ↦ rate k f (y - part T s) T,
    fun T ↦ le_of_eq (abs_of_nonneg (rate_nonneg k _ _ _)), fun X ↦ ?_⟩
  rw [h.1 y X]
  have eq : ∀ T, rate k f (y - part T s) T * (takeAt f y T s) X = f y T X := by
    intro T
    have hr := h.2 (y - part T s) T s
    rw [sub_add_cancel] at hr
    unfold rate
    rw [← hr]
    split
    · rename_i he
      simp [he]
    · rw [one_mul]
  simp only [eq, sub_self, abs_zero, le_refl]

end

theorem split (hl : OuterLWE.Secure FreeSet.index aux)
    (P U Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (f : ∀ i, Affine.Body i → Finset (Fin (dimension i)) → PlantedMasks.Mask i → ℝ)
    (hs : ∀ᶠ i in atTop, Split i (F i) (f i))
    (hu : ∀ᶠ i in atTop, ∀ b T, f i b T ≠ 0 →
      aux i ≤ T.card ∧ Realized i U (f i b T))
    (hv : ∀ᶠ i in atTop, (𝔼 b, ((active i (f i) b).card : ℝ)) ≤ Q.eval i) :
    DigitSlice.Secure noise F := by
  refine secure hl P U Q F hf (fun i ↦ rate i (f i)) f ?_ ?_
    (fun _ _ _ ↦ 0) (by simp) ?_ (by simp; exact negligible_zero)
  · filter_upwards [hu] with i hi b T
    refine ⟨rate_nonneg i _ _ _, fun h ↦ hi b T fun he ↦ h ?_⟩
    simp [rate, he]
  · simpa only [count_rate] using hv
  · exact hs.mono fun i hi ↦ fits_of_split i hi

end FormalProof4FHE.LWE.GSWOneCircular.BlockExpansion
