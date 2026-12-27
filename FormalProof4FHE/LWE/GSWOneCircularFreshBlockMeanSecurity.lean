import FormalProof4FHE.LWE.GSWOneCircularFreshBlockMeanComparison

/-! # Security from a bounded sum with rare affected blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

open NativeHints (upperPart lowerPart adjust record body observeBody)
open NativeBlock (Price Apart Consistent Few shortfall)
open PrecisionGates (twoWidths twoWidths_fits)

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

def Close (m : ℕ) (B δ : ℝ) (F : Y → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (T : I → SetK), (∀ i, m ≤ (T i).card) ∧
    ∃ G, RareShift.Budget (move k T) (band k) B G ∧ ∀ v, |F v - G v| ≤ δ

noncomputable def loss (B δ ε : ℝ) :=
  ((2:ℝ)^PairMass.rounds k - 1)*ε + 2^PairMass.rounds k * δ +
    (2/(band k:ℝ))^PairMass.rounds k * B

theorem estimate {m : ℕ} {B δ ε : ℝ} {D : O} (he : Bounded k D m ε)
    (hc : Close k m B δ (profile k D)) (v : Y) :
    |profile k D v| ≤ loss k B δ ε := by
  obtain ⟨I,hI,hi,T,ht,G,hg,hb⟩ := hc
  exact RareShift.finite (move k T) (l := band k) (by unfold band; positivity) hg hb
    (mixture k T he ht) (PairMass.rounds k) v

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem decay (B : Polynomial ℕ) {ε δ : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i ↑(B.eval i) (δ i) (ε i))) := by
  refine negligible_ofReal_add (negligible_ofReal_add (PairMass.penalty he)
    (PairMass.repetitions hd)) (negligible_of_le ?_ (scaled B PairMass.tail_small))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm _ (↑(B.eval i) : ℝ)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

def Fits (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (B : Polynomial ℕ) (δ : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Close i (d (atRoot i)) ↑(B.eval i) (δ i) (profile i (D i))

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (hf : Fits d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨B,δ,hδ,hf⟩ := hf
  obtain ⟨ε,hε,ht⟩ := uniform d hd hl P
  refine negligible_of_eventuallyLE ?_ (decay B hε hδ)
  filter_upwards [ht,hf] with i hi ho
  rw [original]
  exact ENNReal.ofReal_le_ofReal (estimate i (hi.2 _ (hD i)) ho 0)

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshBlockMean
