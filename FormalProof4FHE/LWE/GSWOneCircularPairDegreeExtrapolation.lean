import FormalProof4FHE.LWE.GSWOneCircularBlockSweepDegree

/-! # Extrapolation to the original key from the block averages -/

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

/-! ## Positive rates and extrapolation to the original experiment -/

section

noncomputable def rate (r : ℕ) : ℝ := 1 / ((r+1:ℕ)^2:ℕ)

theorem nodes {j r : ℕ} (hj : 1 ≤ j) (hh : j ≤ (r+1)^2) :
    0 ≤ rate r * j ∧ rate r * j ≤ 1 ∧ (1 - rate r * j)^((r+1)^2) ≤ 1/2 := by
  have hn : 0 < (r+1)^2 := by positivity
  have hx : 0 ≤ rate r := by unfold rate; positivity
  have hu : rate r * j ≤ 1 := by
    rw [rate,one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  refine ⟨mul_nonneg hx (by positivity),hu,?_⟩
  refine le_trans ?_ (NativeCube.geometric _ hn)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (sub_le_sub_left (le_mul_of_one_le_right hx (by exact_mod_cast hj)) _) _

theorem rare {j r h M : ℕ} (hj : 1 ≤ j) (hh : j ≤ (r+1)^2)
    (hm : (r+1)^2 * h ≤ M) :
    (1 - rate r * j)^M ≤ (1/2:ℝ)^h := by
  obtain ⟨hx,hu,he⟩ := nodes hj hh
  refine (pow_le_pow_of_le_one (sub_nonneg.mpr hu) (sub_le_self _ hx) hm).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hu) _) he h

theorem interpolate {r : ℕ} {δ ε : ℝ} (f : ℝ → ℝ)
    (hp : ∃ P : Polynomial ℝ, P.natDegree ≤ r ∧ ∀ x : ℝ, 0 ≤ rate r*x → rate r*x ≤ 1 →
      |f x - P.eval x| ≤ δ)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ (r+1)^2 → |f j| ≤ ε) :
    |f 0| ≤ δ + (2*((r+1:ℕ):ℝ)) * (δ + ε) := by
  obtain ⟨P,hP,ha⟩ := hp
  have hz := ha 0 (by simp) (by simp)
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (P.eval 0))).trans ?_
  refine add_le_add hz (Extrapolate.origin_bound 1 P (Nat.lt_succ_of_le hP) _ ?_)
  intro j hj hh
  rw [one_mul] at hh
  obtain ⟨hx,hu,_⟩ := nodes hj hh
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (f j))).trans ?_
  rw [abs_sub_comm]
  exact add_le_add (ha _ hx hu) (he _ hj hh)

end

/-! ## The unmodified key from a sum of arbitrary size -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

theorem unit (D : O) (v : Y) : |profile k D v| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro s _
  unfold BlockMean.test IntervalDepth.observe
  exact ControlSlots.unit_gap (NativeParity.run_range _ _ _ _) (NativeParity.run_range _ _ _ _)

noncomputable def loss (r : ℕ) (δ ε : ℝ) :=
  δ + (2*((r+1:ℕ):ℝ)) * (δ + ((1/2:ℝ)^band k + ε))

theorem finite {I : Type} [Fintype I] {H : I → SetK} {m a r : ℕ} {δ ε : ℝ}
    (hp : Packing H m) (hn : (r+1)^2 * band k ≤ Fintype.card I)
    (D : O) (hε : 0 ≤ ε)
    (hm : ∀ i v, |BlockMean.average k (H i) a (profile k D) v| ≤ ε)
    (hf : Approximates k a r δ (profile k D)) (v : Y) :
    |profile k D v| ≤ loss k r δ ε := by
  let f (x : ℝ) := sweep k a H (rate r*x) (profile k D) Finset.univ.toList v
  have hz : f 0 = profile k D v := by simp only [f,mul_zero,BlockSweep.zero]
  rw [← hz]
  refine interpolate f (BlockSweep.approximate k a H hp hf (rate r) v) ?_
  intro j hj hh
  obtain ⟨hx,hu,_⟩ := nodes hj hh
  refine (BlockSweep.estimate k a H hx hu hε _ (unit k D) hm Finset.univ.toList v).trans ?_
  rw [Finset.length_toList,Finset.card_univ]
  exact add_le_add (rare hj hh hn) le_rfl

theorem count_fit (r : ℕ) :
    (r+1)^2 * band k ≤ Fintype.card (Name (band k * (r+1))) := by
  simp only [Name,Fintype.card_prod,Fintype.card_fin,← sq,mul_pow,mul_comm ((r+1)^2)]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairDegree
