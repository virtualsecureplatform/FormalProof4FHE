import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareOrdinary

/-! # A lower bound on error for arbitrary efficient affine predictions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {k : ℕ}
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

variable (h : LayoutFit k l (publicSamples k)) (L : Layout k i)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)


include L in
theorem batch_bound (hk : 1 ≤ k) {F : TrialRow} {J : Polynomial ℕ}
    (hf : Fast k F (J.eval k)) {δ : ℝ} (hd : SmallGap l ((price J).eval k) δ) :
    1/4 ≤ Public.mistake k ρ h i.val (always k F) + (fee ρ l + fee ρ l) + δ + δ := by
  have ht := Span.mono_E wide (fun u ↦ joint h L hk u hf hd)
  simp only [expectation_const,expectation_add,clean_expect] at ht
  exact ht.trans (add_le_add (add_le_add (clean_bound h L ρ F) le_rfl) le_rfl)

theorem lower_bound (hl : Hard sideDim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, (∀ t, 0 ≤ ε t) ∧ negligible (fun t ↦ ENNReal.ofReal (ε t)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (F : Batch (atRoot t) → Equation t),
        Fast t F (J.eval t) → 1/4 - ε t ≤ Public.mistake t ρ h i.val (always t F) := by
  obtain ⟨δ,hn,hd,hb⟩ := Rectangle.envelope hl (Rectangle.price J)
  have he : negligible (fun t ↦ ENNReal.ofReal (fee ρ (atRoot t))) := index_negligible (small_fee ρ)
  refine ⟨fun t ↦ fee ρ (atRoot t)+fee ρ (atRoot t)+δ t+δ t,?_,
    negligible_ofReal_add (negligible_ofReal_add (negligible_ofReal_add he he) hd) hd,?_⟩
  · intro t; have := hn t; unfold fee Reduction.loss; positivity
  filter_upwards [eventually_ge_atTop 1] with t ht
  intro h j F hf
  obtain ⟨L⟩ := layout t j
  have hx := batch_bound h L ρ ht hf (hb t)
  linarith only [hx]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
