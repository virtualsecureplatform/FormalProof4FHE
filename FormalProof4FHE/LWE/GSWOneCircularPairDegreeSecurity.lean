import FormalProof4FHE.LWE.GSWOneCircularPairDegreeExtrapolation

/-! # Approximation by sums with limited dependence on pair responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairDegree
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

open ResponseBasis (Pair reference vector firstLevel)
open LocalLevels (phases)

open BlockMean (Uniform SmallMeans)

open BlockMean (Coins profile)
open PairPacking (Supported Packing)

open BlockSweep (Approximates Expansion sweep)
open PairPacking (Name)

/-! ## Keeping interpolation and approximation errors negligible -/

section

theorem bounded {r : ℕ → ℕ} (hr : PairPacking.Range r) :
    ∀ᶠ i in atTop, r i ≤ dimension i := by
  obtain ⟨b,hb,h⟩ := hr
  filter_upwards [h,eventually_ge_atTop 1] with i hi he
  exact (Nat.pow_le_pow_iff_left hb.ne').mp
    ((Nat.le_mul_of_pos_right _ he).trans hi)

theorem decay {r : ℕ → ℕ} (hr : PairPacking.Range (fun i ↦ r i + 1))
    {δ ε : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i (r i) (δ i) (ε i))) := by
  have hh := scaled (2*size) (negligible_ofReal_add hd
    (negligible_ofReal_add IntervalBits.decay he))
  refine negligible_ofReal_add hd (negligible_of_eventuallyLE ?_ hh)
  filter_upwards [bounded hr] with i hi
  rw [ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq]
  exact_mod_cast Nat.mul_le_mul_left 2 hi

theorem estimate {j a r : ℕ → ℕ} (h : Valid j a)
    (hr : PairPacking.Range (fun i ↦ r i + 1))
    {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Approximates i (a i) (r i) (δ i) (profile i D) →
          ∀ v, |profile i D v| ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := BlockMean.uniform h.paid P
  refine ⟨_,decay hr hd hε,?_⟩
  filter_upwards [ht,PairPacking.design h hr] with i hi hm
  obtain ⟨H,hp,hH⟩ := hm
  exact fun D hu hf ↦ finite i hp (count_fit i _) D hi.1 (hH _ _ (hi.2 D hu)) hf

end

/-! ## Security of the complete observation with a low pair degree -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

def Fits (a : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (r : ℕ → ℕ) (δ : ℕ → ℝ), PairPacking.Range (fun i ↦ r i + 1) ∧
    negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Approximates i (a i) (r i) (δ i) (profile i (D i))

theorem security {j a : ℕ → ℕ} (h : Valid j a) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (hf : Fits a D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨r,δ,hr,hδ,hf⟩ := hf
  obtain ⟨ε,hε,ht⟩ := estimate h hr hδ P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ht,hf] with i hi he
  rw [BlockMean.original]
  exact ENNReal.ofReal_le_ofReal (hi _ (hd i) he 0)

theorem exact {j a r : ℕ → ℕ} (h : Valid j a)
    (hr : PairPacking.Range (fun i ↦ r i + 1)) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hf : ∀ᶠ i in atTop, Expansion i (a i) (r i) (profile i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security h P D hd ⟨r,fun _ ↦ 0,hr,?_,hf.mono fun i hi ↦ BlockSweep.exact i _ hi⟩
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Fits a D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg,j,a,hm,ht,h,_⟩ := BlockMean.combined hl
  exact ⟨hc,hg,j,a,hm,ht,h,security h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairDegree
