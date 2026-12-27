import FormalProof4FHE.LWE.GSWOneCircularPairPackingSupport

/-! # Independent block randomization at a common rate -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockSweep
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

/-! ## Applying independent block averages at a common rate -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))
noncomputable def sweep (x : ℝ) (F : Y → ℝ) : List I → Y → ℝ
  | [] => F
  | i :: L => fun v ↦ (1-x)*sweep x F L v + x*(BlockMean.average k (H i) a (sweep x F L) v)

theorem zero (F : Y → ℝ) (L : List I) : sweep k a H 0 F L = F := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [sweep,ih]

theorem distribute (S : SetK) (x : ℝ) (F G : Y → ℝ) (v : Y) :
    BlockMean.average k S a (fun y ↦ (1-x)*F y + x*G y) v =
    (1-x)*BlockMean.average k S a F v + x*BlockMean.average k S a G v := by
  simp only [BlockMean.average,Finset.expect_add_distrib,← Finset.mul_expect]

theorem commute (S : SetK) (x : ℝ) (F : Y → ℝ) (L : List I) :
    BlockMean.average k S a (sweep k a H x F L) = sweep k a H x (BlockMean.average k S a F) L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [sweep,sweep,← ih]
    funext v
    rw [distribute,BlockMean.commute k S (H i)]

theorem add (x : ℝ) (F G : Y → ℝ) (L : List I) :
    sweep k a H x (F+G) L = sweep k a H x F L + sweep k a H x G L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext v
    simp only [sweep,ih,Pi.add_apply,BlockMean.average,Finset.expect_add_distrib]
    ring

theorem sub (x : ℝ) (F G : Y → ℝ) (L : List I) :
    sweep k a H x (F-G) L = sweep k a H x F L - sweep k a H x G L := by
  rw [eq_sub_iff_add_eq,← add,sub_add_cancel]

theorem mix {x b c : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) {s t : ℝ}
    (hs : |s| ≤ b) (ht : |t| ≤ c) :
    |(1-x)*s + x*t| ≤ (1-x)*b + x*c := by
  have hn := sub_nonneg.mpr hu
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hn]
  exact add_le_add (mul_le_mul_of_nonneg_left hs hn) (mul_le_mul_of_nonneg_left ht hx)

end

/-! ## A bound independent of how many blocks are selected -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k

variable (a : ℕ)

variable {I : Type} (H : I → Finset (Fin (dimension k)))

theorem contract {x b : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (F : Y → ℝ)
    (hf : ∀ v, |F v| ≤ b) (L : List I) (v : Y) :
    |sweep k a H x F L v| ≤ b := by
  induction L generalizing v with
  | nil => exact hf v
  | cons i L ih =>
    have he : |BlockMean.average k (H i) a (sweep k a H x F L) v| ≤ b :=
      (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ih _)
    rw [sweep]
    exact (mix hx hu (ih _) he).trans_eq (by ring)

theorem estimate {x ε : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hε : 0 ≤ ε)
    (F : Y → ℝ) (hf : ∀ v, |F v| ≤ 1)
    (hm : ∀ i v, |BlockMean.average k (H i) a F v| ≤ ε)
    (L : List I) (v : Y) :
    |sweep k a H x F L v| ≤ (1-x)^L.length + ε := by
  induction L generalizing v with
  | nil =>
    rw [sweep,List.length_nil,pow_zero]
    exact (hf v).trans (le_add_of_nonneg_right hε)
  | cons i L ih =>
    have he : |BlockMean.average k (H i) a (sweep k a H x F L) v| ≤ ε := by
      rw [commute]
      exact contract k a H hx hu _ (hm i) L v
    rw [sweep,List.length_cons,pow_succ]
    exact (mix hx hu (ih _) he).trans_eq (by ring)

theorem stable {x ε : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) {F G : Y → ℝ}
    (hf : ∀ v, |F v - G v| ≤ ε) (L : List I) (v : Y) :
    |sweep k a H x F L v - sweep k a H x G L v| ≤ ε := by
  rw [← Pi.sub_apply,← sub]
  exact contract k a H hx hu _ hf L v

theorem skip {i : I} {F : Y → ℝ} (hi : BlockMean.average k (H i) a F = F)
    (x : ℝ) (L : List I) : sweep k a H x F (i :: L) = sweep k a H x F L := by
  funext v
  rw [sweep,commute,hi]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockSweep
