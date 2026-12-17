import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonSeparation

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

namespace Orbit

namespace Canon
variable (p : Pairing k) (c : Edge k → ZMod (radixSize k))

noncomputable def observe (F : Secret k → (Tr) → ℝ) :=
  𝔼 s : Secret k, 𝔼 r : Tape, 𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      F s (upperTranslate k (coarseView k (coarseUnit k) A s (integerBox k (rootRadius k) x))
        (shift k p (draw k r) + c))

theorem reveal (U : Vertices) (h : U ⊆ p.left)
    (F : (Fin N → ℕ) → (Tr) → Bool) :
    observe k p c (fun s X ↦ flag (F (profile k (sub k p U h) s) X = true)) =
      𝔼 x : Tape, rate k (sub k p U h)
        (shift k p (Rectangle.retain k (Finset.univ \ (U ×ˢ U)) (draw k x)) + c)
        F (coarseUnit k) (rootRadius k) := by
  unfold observe rate probe
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [← fresh k (U ×ˢ U)]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  have he : draw k (merge k (U ×ˢ U) x y) =
      Rectangle.retain k (U ×ˢ U) (draw k y) + Rectangle.retain k (Finset.univ \ (U ×ˢ U)) (draw k x) := by
    funext j
    by_cases hj : j ∈ U ×ˢ U <;> simp [Rectangle.retain,draw,merge,hj]
  rw [he,add,restrict_shift k p U h,add_assoc]

def readProfile (z : Fin N → ℕ) : Secret k := fun i ↦ decide (z i = 1)

theorem read_exterior (s : Secret k) (i : Fin N) (hi' : i ∉ zone k p) :
    readProfile k (profile k p s) i = s i := by
  simp only [zone,Finset.mem_union,not_or] at hi'
  cases hs : s i <;> simp [readProfile,profile,hi'.1,hi'.2,hs,countBit]

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
