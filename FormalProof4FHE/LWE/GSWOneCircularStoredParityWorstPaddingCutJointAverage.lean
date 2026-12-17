import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointConditional

/-! # Averaging over genuine coarse transcripts -/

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

variable {ι β : Type} [AddCommGroup β]
variable (P : Pattern k ι β) (v c : Edge k → ZMod (radixSize k)) (q₀ : ZMod (radixSize k))
variable (w : Fin (dimension k) → ι) (U : β → ZMod (radixSize k))

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) {l : ℕ}

variable [Fintype ι] [Nonempty ι] [Fintype β] [NeZero l] {γ : Type}
variable (M : γ → β → ZMod (radixSize k))

abbrev Sample (u b : ℕ) := ShortMasks k u × Secret k × (Edge k → Fin (2*b+1))

noncomputable def mean (d b : ℕ) (x : Z) :=
  𝔼 t : Z, value k f d b (translate k v c (x + q₀*t))

omit [Fintype ι] [Nonempty ι] [Fintype β] in
theorem mean_eq (d b : ℕ) (a : Bool) :
    mean k v c q₀ f d b (amount k P a) =
      𝔼 y : Sample k u b, 𝔼 A, test k P v c q₀ f d y.1 y.2.1 (integerBox k b y.2.2) a A := by
  unfold mean value
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product]
  unfold Sample
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro L _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [← Finset.univ_product_univ,Finset.expect_product]
  conv_lhs =>
    arg 2
    ext A
    rw [Finset.expect_comm]
    arg 2
    ext s
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]
  rfl

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
