import FormalProof4FHE.LWE.GSWOneCircularSweepComparisonSupport

/-! # Bounding iterated differences without counting summands -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SweepComparison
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

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

variable {x y τ : ℝ} (h : Rates x y τ)

variable {b ε : ℝ} {F G : Correction.Affine.Body k → ℝ}
include h

theorem lipschitz (L : List I)
    (hb : ∀ v, |F v - G v| ≤ b) (v : Y) :
    |delta k a H x L F v - delta k a H x L G v| ≤ 2*b := by
  simp only [delta,Pi.sub_apply]
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb v)
    (BlockSweep.stable k a H h.lo (low h) hb L v))

theorem powers (L : List I) (hb : ∀ v, |F v - G v| ≤ b) (t : ℕ) (v : Y) :
    |(delta k a H x L)^[t] F v - (delta k a H x L)^[t] G v| ≤ 2^t * b := by
  induction t generalizing v with
  | zero => simpa using hb v
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact lipschitz k a H h L ih v

theorem initial (L : List I) (he : ∀ v, |sweep k a H x F L v| ≤ ε) (t : ℕ) (v : Y) :
    |F v - (delta k a H x L)^[t] F v| ≤ (2^t - 1)*ε := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    have h₁ : |F v - delta k a H x L F v| ≤ ε := by
      rw [delta,Pi.sub_apply,sub_sub_cancel]
      exact he v
    rw [Function.iterate_succ_apply']
    refine (abs_sub_le _ (delta k a H x L F v) _).trans
      ((add_le_add h₁ (lipschitz k a H h L ih v)).trans_eq ?_)
    ring

variable [Fintype I]

theorem finite {m r : ℕ} (hp : Packing H m) (hr : (r:ℝ)*y ≤ 1/2)
    {B : ℝ} (hg : Budget k a r B G)
    (hb : ∀ v, |F v - G v| ≤ b)
    (he : ∀ v, |sweep k a H x F Finset.univ.toList v| ≤ ε) (t : ℕ) (v : Y) :
    |F v| ≤ (2^t - 1)*ε + 2^t * b + (2*τ)^t * B := by
  let d := (delta k a H x Finset.univ.toList)^[t]
  have hi : |F v - d G v| ≤ (2^t - 1)*ε + 2^t * b :=
    (abs_sub_le _ (d F v) _).trans (add_le_add
      (initial k a H h _ he t v) (powers k a H h _ hb t v))
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (d G v))).trans
    (add_le_add hi (bound k a (iterate k a H h hp hr hg t) v))

end

end FormalProof4FHE.LWE.GSWOneCircular.SweepComparison
