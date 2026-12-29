import FormalProof4FHE.LWE.GSWOneCircularRoundOrdinaryGates

/-! # Security for ordinary rounded equations and the remaining change -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open RoundTriangle (Report truncate report)
open Sketch (accept)

section

variable (u : AnchoredHint.Range)
local notation "m" => VectorOnly.useRange u
local notation "keys" i:arg => Bits (DimFamily.len (VectorOnly.useRange u) i)
local notation "test" i:arg => RoundTriangle.Input (VectorOnly.useRange u) i → ProbComp Bool
local notation "wire" i:arg => RoundTriangle.signals (VectorOnly.useRange u) i
local notation "judge" i:arg D:arg => RoundTriangle.observer (VectorOnly.useRange u) i D
local notation "entry" i:arg b:arg => RoundTriangle.draw (VectorOnly.useRange u) i b
local notation "delta" i:arg b:arg F:arg => RoundTriangle.bias (VectorOnly.useRange u) i b F
local notation "chargeAt" i:arg =>
  fee (DimFamily.len (VectorOnly.useRange u) i) (narrowPrecision (atRoot i)) (2^(RoundTriangle.tail i))
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "errorAt" i:arg s:arg F:arg => conditional (VectorOnly.useRange u) i s F

theorem estimate (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → L) (F : L → (test i)),
          (∀ l, Mixture (wire i) (F l) (P.eval i)) →
          (𝔼 s, errorAt i s (F (z s))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := VectorOnly.estimate u hl (budget P) J
  refine ⟨fun i ↦ chargeAt i + ε i,negligible_ofReal_add (small m) he,?_⟩
  filter_upwards [smaller,large m,h] with i hk hd hi
  intro L hL hj z F hf
  have hv := hi L hj z (fun _ ↦ 0) (fun j ↦ compile m i (F j))
    (fun j ↦ efficient m i hk P _ (hf j))
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦ finite m i hk hd s (F (z s))
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add le_rfl hv)

theorem untagged (hl : Hard u.dim) (P : Polynomial ℕ) (F : ∀ i, test i)
    (hf : ∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (delta i false (F i))) := by
  obtain ⟨ε,he,h⟩ := estimate u hl P 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hf] with i hi hv
  exact ENNReal.ofReal_le_ofReal ((aggregate m i _).trans
    (hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ F i) (fun _ ↦ hv)))

noncomputable def gap (i : ℕ) (F : test i) := |score (entry i true) F - score (entry i false) F|

theorem close (hl : Hard u.dim) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - gap u i (judge i (D i))|) := by
  have h := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl
  have ht := untagged u hl (NativeTriangle.budget P) (fun i ↦ judge i (D i))
    (smaller.mono fun i hi ↦ RoundTriangle.efficient m i hi P _ (hd i))
  refine negligible_of_le ?_ (negligible_ofReal_add (RoundTriangle.small_difference m h P D hd) ht)
  intro i
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  unfold RoundTriangle.bias gap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

theorem circular_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap u i (judge i (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close u hl P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close u hl P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem sufficient (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap u i (F i)))) : Circular := by
  apply (circular_iff u hl).mpr
  intro P D hd
  exact hs (NativeTriangle.budget P) (fun i ↦ judge i (D i))
    (smaller.mono fun i hi ↦ RoundTriangle.efficient m i hi P _ (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
