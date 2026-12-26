import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointScale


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

/-! # From a body translation gap to joint recovery on an unmodified sample -/

def scaledOffset (v : Offset) (a : Z) : Offset := fun j ↦ a*v j

variable (v c : Edge k → ZMod (radixSize k))
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem zoom (x a t : Z) :
    mean k (scaledOffset k v a) (translate k v c x) 2 f d b t =
    coset k (fun y ↦ value k f d b (translate k v c y)) (a*2) (x+a*t) := by
  apply Finset.expect_congr rfl
  intro r _
  apply congrArg
  funext j
  simp only [translate,scaledOffset]
  ring

attribute [local irreducible] value mean recovery

theorem locate (hk : 1 ≤ k) (δ : ℝ)
    (h : (upperLength k:ℝ)*δ < value k f d b c - value k f d b (c+v)) :
    ∃ i < upperLength k, ∃ x : Z,
      δ < mean k (scaledOffset k v (2^i)) (translate k v c x) 2 f d b 0 -
        mean k (scaledOffset k v (2^i)) (translate k v c x) 2 f d b 1 := by
  let F := fun y ↦ value k f d b (translate k v c y)
  have hz : translate k v c 0 = c := by funext j; simp [translate]
  have ho : translate k v c 1 = c+v := by funext j; simp [translate]
  obtain ⟨i,hi',x,hx⟩ := scale_gap k hk F δ (by simpa only [F,hz,ho] using h)
  refine ⟨i,hi',x,?_⟩
  simpa only [zoom,mul_zero,mul_one,add_zero] using hx

theorem list_recovery (hk : 1 ≤ k) (m : ℕ) (ε : ℝ) (he : 0 < ε)
    (hc : cost k (Fin m → Bool) (2^m) ≤ ε^2)
    (h : (upperLength k:ℝ)*(3*ε) < value k f d b c - value k f d b (c+v)) :
    ∃ i < upperLength k, ∃ x : Z, ∃ w, ∃ r : Fin (2^m) → (Fin m → Z) × Z,
      ε < recovery k (parity k m) (scaledOffset k v (2^i)) (translate k v c x)
        2 w f (parityMenu k m) d b r := by
  obtain ⟨i,hi',x,hx⟩ := locate k v c f d b hk (3*ε) h
  obtain ⟨w,r,hr⟩ := recover k (parity k m) (scaledOffset k v (2^i))
    (translate k v c x) 2 f (l := 2^m) (parityMenu k m) (parity_covers k m) d b ε he
  refine ⟨i,hi',x,w,r,?_⟩
  rw [show (parity k m).step = 1 from rfl] at hr
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [hr,hc,mul_lt_mul_of_pos_left hx he]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
