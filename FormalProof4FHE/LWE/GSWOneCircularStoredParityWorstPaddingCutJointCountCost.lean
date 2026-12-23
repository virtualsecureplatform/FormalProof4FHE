import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointBallot

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (constant adder)

variable {l : ℕ}

theorem tally_val (a b x : Fin l → Bool) :
    (∑ j, if ballot a b x j then (1:ZMod (2^(4*l))) else 0).val = tally a b x := by
  have hb : tally a b x ≤ 4*l := by
    refine le_trans (b := ∑ _j : Bool × Bool × Fin l, (1:ℕ)) (Finset.sum_le_sum ?_) ?_
    · intro j _
      split <;> omega
    simp [Fintype.card_prod]
    omega
  have he : (↑(tally a b x) : ZMod (2^(4*l))) =
      ∑ j, if ballot a b x j then 1 else 0 := by simp [tally]
  rw [← he,ZMod.val_natCast,Nat.mod_eq_of_lt (hb.trans_lt Nat.lt_two_pow_self)]

def countCost (l g : ℕ) := (4*l) * ((4*l)*((g+0+1)+0+1)+adder (4*l)) + 4*l

variable {X : Type} {S : Set (X → Bool)} {g : ℕ}

theorem tally_gates [NeZero l] (a b x : X → Fin l → Bool)
    (ha : ∀ i, Builds S {fun y ↦ a y i} g)
    (hb : ∀ i, Builds S {fun y ↦ b y i} g)
    (hx : ∀ i, Builds S {fun y ↦ x y i} g) :
    Builds S {fun y ↦ decide ((𝔼 i, flag (a y i = true)) + (𝔼 i, flag (b y i = true)) <
      2 * (𝔼 i, flag (x y i = true)))} (countCost l g) := by
  have hh (j : Bool × Bool × Fin l) :
      Builds S {fun y ↦ ballot (a y) (b y) (x y) j} (g+0+1) := by
    rcases j with ⟨(_|_),(_|_),i⟩
    · exact combine (hb i) (Builds.constant _ false) (fun u _ ↦ !u)
    · exact combine (ha i) (Builds.constant _ false) (fun u _ ↦ !u)
    all_goals exact (hx i).budget (by omega)
  have hq : (2:ℕ)^(4*l) = 2^(4*l) := rfl
  have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun j ↦ IntervalCover.Circuit.Gates.Validation.select (hh j)
      (constant (1:ZMod (2^(4*l))))) Finset.univ
  have ht := IntervalCover.Circuit.Gates.Validation.threshold hq hv (2*l+1)
  simp only [tally_val,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    ← mul_assoc,show 2*2 = (4:ℕ) from rfl] at ht
  simpa only [compare_tally,countCost] using ht

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
