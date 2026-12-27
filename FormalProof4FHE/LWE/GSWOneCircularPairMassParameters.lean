import FormalProof4FHE.LWE.GSWOneCircularSweepComparisonPowers

/-! # A logarithmic number of repetitions for almost quadratic pair supports -/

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

/-! ## Counting pairs up to nearly the square of the key length -/

section

def Range (r : ℕ → ℕ) :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in atTop, (r i + 1)^b * i ≤ (dimension i ^ 2)^b

def side (r : ℕ) := Nat.sqrt r + 1

theorem side_lower (r : ℕ) : r+1 ≤ side r ^ 2 := Nat.lt_succ_sqrt' _

theorem side_upper (r : ℕ) : side r ^ 2 ≤ 4*(r+1) := by
  unfold side
  nlinarith [Nat.sqrt_le' r,Nat.sqrt_le_self r]

theorem smaller {r : ℕ → ℕ} (hr : Range r) :
    PairPacking.Range (fun i ↦ side (r i)) := by
  obtain ⟨b,hb,h⟩ := hr
  refine ⟨4*b,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (4^(2*b))] with i hi ht
  calc
    side (r i) ^ (4*b) * i = (side (r i)^2)^(2*b) * i := by rw [← pow_mul]; ring
    _ ≤ (4*(r i+1))^(2*b) * i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (side_upper _) _)
    _ ≤ i * (r i+1)^(2*b) * i := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    _ = ((r i+1)^b * i)^2 := by rw [mul_pow,← pow_mul,Nat.mul_comm b]; ring
    _ ≤ ((dimension i ^ 2)^b)^2 := Nat.pow_le_pow_left hi _
    _ = dimension i ^ (4*b) := by rw [← pow_mul,← pow_mul]; ring

theorem count (h r : ℕ) :
    (h*(r+1))*h ≤ Fintype.card (Name (h * side r)) := by
  simp only [Name,Fintype.card_prod,Fintype.card_fin,← sq,mul_pow]
  exact (show h*(r+1)*h = h^2*(r+1) by ring).le.trans
    (Nat.mul_le_mul_left _ (side_lower _))

end

/-! ## Choosing the two averaging rates and bounding the first average -/

section

noncomputable def firstRate (h r : ℕ) : ℝ := 1/((h*(r+1):ℕ):ℝ)
noncomputable def secondRate (r : ℕ) : ℝ := 1/(2*((r:ℝ)+1))
noncomputable def ratio (h : ℕ) : ℝ := 2/(h:ℝ)

theorem rates {h : ℕ} (hh : 2 ≤ h) (r : ℕ) :
    Rates (firstRate h r) (secondRate r) (ratio h) := by
  have hu : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hn : 0 < (h:ℝ) := by linarith
  simp only [firstRate,secondRate,ratio,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine ⟨by positivity,?_,?_,by positivity,?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hu (by positivity))
  · exact div_le_self zero_le_one (by linarith [(Nat.cast_nonneg (α := ℝ) r)])
  apply le_of_eq
  field_simp

theorem threshold (r : ℕ) : (r:ℝ)*secondRate r ≤ 1/2 := by
  rw [secondRate,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rare {h M : ℕ} (hh : 2 ≤ h) (r : ℕ) (hm : (h*(r+1))*h ≤ M) :
    (1 - firstRate h r)^M ≤ (1/2:ℝ)^h := by
  have hx := rates hh r
  have hn := sub_nonneg.mpr (SweepComparison.low hx)
  refine (pow_le_pow_of_le_one hn (sub_le_self _ hx.lo) hm).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hn _) (NativeCube.geometric _ (by positivity)) h

end

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

variable {a r : ℕ}

abbrev Idx (r : ℕ) := Name (band k * side r)

theorem first_bound {ε : ℝ} (hh : 2 ≤ band k) (hε : 0 ≤ ε)
    (H : Idx k r → SetK) (D : O)
    (hm : ∀ i v, |BlockMean.average k (H i) a (profile k D) v| ≤ ε) (v : Y) :
    |sweep k a H (firstRate (band k) r) (profile k D) Finset.univ.toList v| ≤
      (1/2:ℝ)^band k + ε := by
  have hx := rates hh r
  refine (BlockSweep.estimate k a H hx.lo (SweepComparison.low hx) hε _
    (PairDegree.unit k D) hm _ v).trans ?_
  rw [Finset.length_toList,Finset.card_univ]
  exact add_le_add (rare hh r (count _ _)) le_rfl

end

/-! ## A logarithmic number of repetitions leaves negligible error -/

section

def rounds (k : ℕ) := Nat.log 2 k + 1

theorem leaves {k : ℕ} (hk : 1 ≤ k) : 2^rounds k ≤ 2*k := by
  rw [rounds,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega : k ≠ 0))

theorem grows : Tendsto band atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [IntervalBits.log_grows.eventually (eventually_ge_atTop b)] with i hi
  exact (hi.trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

noncomputable def tail (i : ℕ) := (2*ratio (band i))^rounds i

theorem tail_small : negligible (fun i ↦ ENNReal.ofReal (tail i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold tail ratio; positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by unfold tail ratio; positivity) ?_ ht
  filter_upwards [grows.eventually (eventually_ge_atTop (4*2^(b+1))),
    eventually_ge_atTop 1] with i hi hp
  have hw : 0 < (band i:ℝ) := by
    have : 0 < band i := lt_of_lt_of_le (by positivity) hi
    positivity
  have hx : 2*ratio (band i) ≤ 1 / (2:ℝ)^(b+1) := by
    rw [ratio,← mul_div_assoc,div_le_div_iff₀ hw (by positivity),one_mul]
    norm_num
    exact_mod_cast hi
  have hz : i^(b+1) ≤ (2^(b+1))^rounds i := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le _
  change (i:ℝ)^b * tail i ≤ (i:ℝ)⁻¹
  unfold tail
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold ratio; positivity) hx _) (by positivity)).trans ?_
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_succ]
  exact_mod_cast hz

theorem repetitions {ε : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((2:ℝ)^rounds i * ε i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled (2*Polynomial.X) h)
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  exact_mod_cast leaves hi

theorem penalty {ε : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (((2:ℝ)^rounds i - 1) * ε i)) := by
  refine negligible_of_le ?_ (repetitions h)
  intro i
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one))
    (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMass
