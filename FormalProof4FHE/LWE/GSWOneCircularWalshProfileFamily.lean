import FormalProof4FHE.LWE.GSWOneCircularWalshProfileBound
import FormalProof4FHE.LWE.GSWOneCircularNativeWindowShared

/-! # The original key with a block chosen from the public data -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProfile

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_bound oneNorm oneNorm_mean middle contrast retained)

/-! ## A profile chosen separately in each class of normalized views -/

section

open OracleComp BoundedMoment Filter
open scoped FormalProof4FHE ENNReal
open WalshBand (scale_cancel)
open WalshMatch (partialMean portionSum value)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay payoff)
open NativeOrientation (select pivot normal select_normal act)
open NativeWindow (Shared Wide wide)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "im" => HelperEntropy.Image k
local notation "degree" => NativeAux.bits k + k
local notation "Block" => Finset (Fin N)
local notation "clean" Y:arg => select k Y = emptyBits
local notation "sim" => (Fin N → im) → im → Obs

theorem same_select (hw : Wide k) (I : Block) (X Y : Obs) (hs : Shared k I X Y) :
    select k X = select k Y := by
  funext i
  have he := congrFun (congrFun hs.1 i) (pivot k i)
  simp only [NativeRows.publicMask,Matrix.of_apply] at he
  by_cases hi : i ∈ I
  · simp only [hi,ite_true] at he
    simp only [select,NativeWindow.parity k hw _ _ he]
  simp only [hi,ite_false] at he
  simp only [select,he]

theorem same_normal (hw : Wide k) (I : Block) (X Y : Obs) (hs : Shared k I X Y) :
    Shared k I (normal k X) (normal k Y) := by
  rw [normal,normal,same_select k hw I X Y hs]
  exact NativeWindow.act_shared k I X Y hs _

theorem same_row (d : offer) (X : Obs) : row k d (normal k X) = row k d X := by
  have he : normal k (normal k X) = normal k X :=
    NativeOrientation.normal_act k _ _
  funext a
  simp only [row,OrientationRank.table,Matrix.of_apply,he]

/-- The block may depend on the normalized view. Changing just its
upper mask digits must preserve the block. One profile covers every such view. -/
def Local (d : offer) :=
  ∃ A : Obs → Block, ∀ X, (clean X) →
    (∀ Y, (clean Y) → Shared k (A X) Y X → A Y = A X) ∧
      ∃ p, (∀ w, 0 ≤ p w) ∧ Budget (degree) (A X) p ∧
        ∀ Y, (clean Y) → Shared k (A X) Y X → Covers p (row k d Y)

theorem controlled (hw : Wide k) (d : offer) (hd : Local k d)
    (Y : sim) (hy : NativeRows.Local k Y) (z : im) :
    Controlled (degree) (fun T ↦ pay k (family k d) (Y T z)) := by
  obtain ⟨A,h⟩ := hd
  let R := fun T ↦ normal k (Y T z)
  have hh (T) := h (R T) (select_normal k _)
  refine ⟨A ∘ R,?_,?_⟩
  · intro T U he
    exact (hh T).1 (R U) (select_normal k _)
      (same_normal k hw _ _ _ (hy _ U T z he))
  intro T
  obtain ⟨p,hp,ha,hf⟩ := (hh T).2
  refine ⟨p,hp,ha,fun U he ↦ ?_⟩
  have hc := hf (R U) (select_normal k _)
    (same_normal k hw _ _ _ (hy _ U T z he))
  unfold R at hc
  rw [same_row] at hc
  change Covers p (pay k (family k d) (Y U z))
  rw [row_pay]
  exact covers_shift hc _

end

end

/-! ## Upper mask digits at the native fresh parameters -/

section

open OracleComp BoundedMoment Filter
open scoped FormalProof4FHE ENNReal
open WalshBand (scale_cancel)
open WalshMatch (partialMean portionSum value)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay payoff)
open NativeOrientation (select pivot normal select_normal act)
open NativeWindow (Shared Wide wide)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "Half" => (1/2:ℝ)^k
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "origin" => stamp g pub (blank k)
local notation "degree" => NativeAux.bits k + k
local notation "Block" => Finset (Fin N)
local notation "clean" Y:arg => select k Y = emptyBits

/-- A different majorant may be used at each frequency. -/
def Menu (d : offer) :=
  ∃ A : Obs → Block, ∀ X, (clean X) →
    (∀ Y, (clean Y) → Shared k (A X) Y X → A Y = A X) ∧
      ∃ (a : ℕ) (J : Type) (_ : Fintype J) (R : J → K → ℝ),
        Fintype.card J ≤ 2^a ∧ 5*(a+2*(degree)) ≤ (A X).card ∧ (∀ j s, |R j s| ≤ 1) ∧
          ∀ Y, (clean Y) → Shared k (A X) Y X → Majorized R (row k d Y)

theorem of_menu (d : offer) (hm : Menu k d) : Local k d := by
  obtain ⟨A,hh⟩ := hm
  refine ⟨A,fun X hx ↦ ?_⟩
  obtain ⟨hs,a,J,hJ,R,hg,ha,hf,hy⟩ := hh X hx
  exact ⟨hs,_,fun _ ↦ Real.sqrt_nonneg _,envelope_budget _ R hf hg ha,
    fun Y h c ↦ envelope_covers R _ (hy Y h c)⟩

theorem finite (hw : Wide k) (hr : readyAt) (d : offer) (hd : Local k d) :
    value k d ≤ Half := by
  have hh : 2 ≤ 2^height k := by
    refine le_trans ?_ hr.moment
    have := hr.positive
    nlinarith
  unfold value
  split
  next hk =>
    let D := family k d
    have hz : WalshBand.average k hk D (fun _ ↦ 0) = 0 := by
      simp only [WalshBand.average,expectation_const,Finset.expect_const Finset.univ_nonempty]
    conv_lhs => rw [← sub_zero (portionSum _ _ _),← hz]
    refine WalshBand.pointwise k hk D _ _ fun c x e ↦ ?_
    rw [sub_zero]
    refine (comparison _ (NativeCube.representative k _) (exponent k) hh _ ?_).trans_eq
      (scale_cancel k)
    exact fun z ↦ controlled k hw d hd _ (NativeRows.local_sim k hk c x e origin) z
  positivity

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Local i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine (WalshMatch.observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,ready,wide] with i hi hr hw
  exact ENNReal.ofReal_le_ofReal (finite i hw hr (d i) hi)

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Menu i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) :=
  security hl P d hd (h.mono fun i hi ↦ of_menu i _ hi)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProfile
