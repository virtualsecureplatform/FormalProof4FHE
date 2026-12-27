import FormalProof4FHE.LWE.GSWOneCircularPairViewAverages

/-! # Conditions on the stored observer with all masks available -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairView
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

open PairMass (Close)

/-! ## Average budgets and average errors over the actual mask -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Noise" => ProbComp.sampleIID (count k) (IntervalCover.noise k)

local notation "out" => PairBalance.test k

variable {a r : ℕ}

local notation "Near" => PairMass.Close k a r

def Approx (a r : ℕ) (B δ : ℝ) (D : O) :=
  ∃ b e : Mask → ℝ, (𝔼 A, b A) ≤ B ∧ (𝔼 A, e A) ≤ δ ∧
    ∀ A, Close k a r (b A) (e A) (fun v ↦ out D (A,v))

def Exact (a r : ℕ) (B : ℝ) (D : O) :=
  ∀ A, SweepComparison.Budget k a r B (fun v ↦ out D (A,v))

theorem of_exact {D : O} {B : ℝ} (hd : Exact k a r B D) : Approx k a r B 0 D :=
  ⟨fun _ ↦ B,fun _ ↦ 0,by simp,by simp,fun A ↦ ⟨_,hd A,by simp⟩⟩

theorem fixed_noise {D : O} {B δ : ℝ} (hd : Approx k a r B δ D) (s : Ks) (y : Y) :
    Near B δ (fun v ↦ 𝔼 A, out D (A,binaryEmbed s ᵥ* A + (sig s + v) + y)) := by
  obtain ⟨b,e,hb,he,h⟩ := hd
  let F (A : Mask) (v : Y) := out D (A,binaryEmbed s ᵥ* A + (sig s + v) + y)
  have hc (A : Mask) : Near (b A) (e A) (F A) := by
    have heq : F A = fun v ↦ out D (A,binaryEmbed s ᵥ* A + sig s + y + v) := by
      funext v
      simp only [F,← add_assoc,add_right_comm _ v y]
    rw [heq]
    exact move k (h A) _
  exact mono k (average k hc) hb he

theorem fixed {D : O} {B δ : ℝ} (hd : Approx k a r B δ D) (s : Ks) :
    Near (B+1) δ (BlockMean.test k D s) := by
  have he : Near B δ (fun v ↦ adj D s (sig s + v)) := by
    simp only [IntervalDepth.response_eq]
    exact weighted k Noise (fixed_noise k hd s)
  have hz : adj D s 0 ∈ Set.Icc 0 1 := NativeParity.run_range _ _ _ _
  exact reset k he hz

theorem transfer {D : O} {B δ : ℝ} (hd : Approx k a r B δ D) :
    Near (B+1) δ (profile k D) := uniform k (fixed k hd)

end

/-! ## Security of bounded sums with supports chosen after all mask reads -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

def Fits (a : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (r : ℕ → ℕ) (B : Polynomial ℕ) (δ : ℕ → ℝ), PairMass.Range r ∧
    negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, Approx i (a i) (r i) ↑(B.eval i) (δ i) (D i)

theorem security {j a : ℕ → ℕ} (h : Valid j a) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (hf : Fits a D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨r,B,δ,hr,hδ,hf⟩ := hf
  refine PairMass.security h P D hd ⟨r,B+1,δ,hr,hδ,?_⟩
  filter_upwards [hf] with i hi
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  exact transfer i hi

theorem exact {j a r : ℕ → ℕ} (h : Valid j a) (hr : PairMass.Range r)
    (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hf : ∀ᶠ i in atTop, Exact i (a i) (r i) ↑(B.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine security h P D hd ⟨r,B,fun _ ↦ 0,hr,?_,hf.mono fun i hi ↦ of_exact i hi⟩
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

end FormalProof4FHE.LWE.GSWOneCircular.PairView
