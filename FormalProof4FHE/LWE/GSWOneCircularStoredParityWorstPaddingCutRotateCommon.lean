import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateRemoval

/-! # Four public queries on an unchanged graph and target -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Scores" => (PairRows) → ℝ


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

noncomputable def maskDifference (l : Edge k) (F : Scores) (X : PairRows) :=
  let V := X + pulse k l l.val.1 1
  𝔼 t : Z, ((F X - F V) - (F (X + pulse k l l.val.2 t) - F (V + pulse k l l.val.2 t)))

omit [NeZero u] in
theorem difference_rotation (l : Edge k) (F : Scores) (X : PairRows) :
    maskDifference k l F X = F X - rotateRow k l (-1) F X := by
  simp only [maskDifference,rotateRow,Rotation.move,Rotation.project,neg_neg,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  ring

noncomputable def graphDifference (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) :=
  𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      maskDifference k l (fun X ↦ flag (g X = trialEven k s v))
        (mixedView k L Y s (coarseView k (coarseUnit k) A s
          (integerBox k (rootRadius k) x)))

theorem graph_difference (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) (hl : l ∈ L) :
    graphDifference k L Y v g l =
      mixedHit k L Y v g - mixedHit k (L \ {l}) (Function.update Y l 0) v g := by
  simp only [graphDifference,difference_rotation,Finset.expect_sub_distrib,mixedHit]
  refine congrArg (fun r : ℝ ↦ mixedHit k L Y v g - r) ?_
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × ShortMasks k D)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm
    (s := (Finset.univ : Finset (ShortMasks k (carryMod k) × ShortMasks k D)))]
  apply Finset.expect_congr rfl
  intro x _
  exact rotate_erase k L Y l hl (coarseUnit k) s (integerBox k (rootRadius k) x)
    (fun X ↦ flag (g X = trialEven k s v))

theorem critical_difference (j : Edge k) (L : Edges) (Y : Table) (v : Secret k)
    (g : (Tr) → Bool) (hc : CriticalGraph k j v g L Y) (l : Edge k) (hl : l ∈ L) :
    edgePrice k ≤ graphDifference k L Y v g l := by
  rw [graph_difference k L Y v g l hl]
  simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using
    hc.2.2.2.1 {l} (Finset.singleton_subset_iff.mpr hl) (Function.update Y l 0)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
