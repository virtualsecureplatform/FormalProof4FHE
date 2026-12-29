import FormalProof4FHE.LWE.GSWOneCircularPhaseLinkBound

/-! # The original advantage against a different second secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open NativeTriangle (move)
open PrecisionGates (twoWidths twoWidths_fits)

open TableShift (phase)
open SplitSeed (judge Matches distance)

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
    (X : ∀ i, S i → Bits (m.len i))
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "eta" i:arg => NativeTriangle.cost m i
local notation "see" i:arg D:arg x:arg t:arg => kernel m i D (X i x) t
local notation "ref" i:arg D:arg =>
  score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) D
local notation "rho" i:arg => StoredParity.Circuit.Correction.Worst.loss i

variable (T : ∀ i, S i → Bits (m.len i))

noncomputable def contrast (i : ℕ) (D : ViewObserver i) :=
  |𝔼 x, (see i D x (X i x) - see i D x (T i x))|

theorem cost (i : ℕ) [Nonempty (S i)] (hk : atRoot i ≤ i)
    (he : narrowPrecision (atRoot i) ≤ 2^atRoot i)
    (D : ViewObserver i) :
    |adv i D - contrast m X T i D| ≤ TableSeed.error i D +
      ((eta i + rho i) + 𝔼 x, |see i D x (T i x) - ref i D|) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (MaskLift.endpoints i D) ?_)
  rw [abs_sub_comm,contrast]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [Finset.expect_sub_distrib,MaskLift.target,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_const (ι := S i) Finset.univ_nonempty (BareTriangle.realMean i D)]
    exact NativeBias.uniform_average _ _ fun x ↦ diagonal m i hk he _ (X i x)
  have h := Finset.abs_expect_le Finset.univ fun x ↦ see i D x (T i x) - ref i D
  rwa [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h

theorem close (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ht : ∀ᶠ i in atTop, ∀ x, X i x ≠ T i x)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - contrast m X T i (D i)|) := by
  have hb := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension twoWidths_fits hl) P D hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hb (negligible_ofReal_add
    (negligible_ofReal_add (NativeTriangle.cost_small m) SparseFlip.small_loss)
    (all_wrong m X hl hx T ht P D hd)))
  filter_upwards [smaller,NativeTriangle.narrow_eventually,hx] with i hi he hv
  let _ := hv.1
  exact ENNReal.ofReal_le_ofReal (cost m X T i hi he (D i))

theorem circular_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ht : ∀ᶠ i in atTop, ∀ x, X i x ≠ T i x) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (contrast m X T i (D i))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X T hl hx ht P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close m X T hl hx ht P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseLink
