import FormalProof4FHE.LWE.GSWOneCircularPairMassParameters

/-! # Unrestricted polynomial gate budgets with a bound on the sum of magnitudes -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMass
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

open PairPacking (Meets)

open BlockMean (average)

open SweepComparison (Rates)
open scoped Topology

/-! ## A uniform estimate at all response offsets -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

variable {a r : ℕ}

def Close (a r : ℕ) (B δ : ℝ) (F : Y → ℝ) :=
  ∃ G, SweepComparison.Budget k a r B G ∧ ∀ v, |F v - G v| ≤ δ

noncomputable def loss (B δ ε : ℝ) :=
  ((2:ℝ)^rounds k - 1)*((1/2:ℝ)^band k + ε) + 2^rounds k * δ + tail k * B

theorem finite {ε δ B : ℝ} {m : ℕ} {H : Idx k r → SetK}
    (hh : 2 ≤ band k) (hε : 0 ≤ ε) (hp : Packing H m) (D : O)
    (hm : ∀ i v, |BlockMean.average k (H i) a (profile k D) v| ≤ ε)
    (hd : Close k a r B δ (profile k D)) (v : Y) :
    |profile k D v| ≤ loss k B δ ε := by
  obtain ⟨G,hg,he⟩ := hd
  exact SweepComparison.finite k a H (rates hh r) hp (threshold r) hg he
    (first_bound k hh hε H D hm) (rounds k) v

end

section

theorem decay (B : Polynomial ℕ) {ε δ : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i ↑(B.eval i) (δ i) (ε i))) := by
  have ht : negligible (fun i ↦ ENNReal.ofReal (tail i * (↑(B.eval i):ℝ))) := by
    simpa only [mul_comm (tail _)] using scaled B tail_small
  exact negligible_ofReal_add
    (negligible_ofReal_add (penalty (negligible_ofReal_add IntervalBits.decay he))
      (repetitions hd)) ht

theorem estimate {j a r : ℕ → ℕ} (h : Valid j a) (hr : Range r) (B : Polynomial ℕ)
    {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        Close i (a i) (r i) ↑(B.eval i) (δ i) (profile i D) →
          ∀ v, |profile i D v| ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := BlockMean.uniform h.paid P
  refine ⟨_,decay B hε hd,?_⟩
  filter_upwards [ht,PairPacking.design h (smaller hr),grows.eventually (eventually_ge_atTop 2)]
    with i hi hm hh
  obtain ⟨H,hp,hH⟩ := hm
  exact fun D hu hf ↦ finite i hh hi.1 hp D (hH _ _ (hi.2 D hu)) hf

end

/-! ## Almost quadratic pair supports with a pointwise bound on summand magnitudes -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem ninth (c : ℕ) : Range (fun i ↦ c*(i+1)^9) := by
  refine ⟨2,by decide,?_⟩
  filter_upwards [eventually_ge_atTop ((c+1)^2)] with i hi
  have ht : c*(i+1)^9 + 1 ≤ (c+1)*(i+1)^9 := by
    rw [Nat.succ_mul]
    have : 0 < (i+1)^9 := by positivity
    omega
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)).trans ?_
  rw [mul_pow (c+1)]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)).trans ?_
  rw [Correction.Worst.Padding.dim_formula]
  calc
    _ ≤ (i+1)*((i+1)^9)^2*(i+1) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.le_succ i)) (Nat.le_succ i)
    _ = (((i+1)^5)^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _) _

def Fits (a : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (r : ℕ → ℕ) (B : Polynomial ℕ) (δ : ℕ → ℝ), Range r ∧
    negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Close i (a i) (r i) ↑(B.eval i) (δ i) (profile i (D i))

theorem security {j a : ℕ → ℕ} (h : Valid j a) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (hf : Fits a D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨r,B,δ,hr,hδ,hf⟩ := hf
  obtain ⟨ε,hε,ht⟩ := estimate h hr B hδ P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [ht,hf] with i hi he
  rw [BlockMean.original]
  exact ENNReal.ofReal_le_ofReal (hi _ (hd i) he 0)

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Fits a D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg,j,a,hm,ht,h,_⟩ := BlockMean.combined hl
  exact ⟨hc,hg,j,a,hm,ht,h,security h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMass
