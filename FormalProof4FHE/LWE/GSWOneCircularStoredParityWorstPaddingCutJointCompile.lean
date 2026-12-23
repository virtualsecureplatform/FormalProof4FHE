import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointCountCost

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

variable {ι β : Type} [AddCommGroup β] {l : ℕ} [NeZero l]

theorem compile_bit (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (P : Pattern k ι β) (v c : Offset)
    (q₀ : Z) (w : Fin N → ι) (U : β → Z) (r : Fin l → β × Z) (i : Fin N) :
    Builds Src {fun X ↦ candidate k P v c q₀ w U f r X i}
      (countCost l ((planBudget 0+J).eval k)) := by
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  let F := fun H a (X : Tr) j ↦
    f (changeUpper k (fun _ ↦ plan k P v c q₀ w U (r j) H a) X)
  have hh (H a j) : Builds Src {fun X ↦ F H a X j} ((planBudget 0+J).eval k) := by
    let Y := plan k P v c q₀ w U (r j) H a
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (plan_gates k _ hr (u := carryMod k) (fun _ ↦ Y) 0
        (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)).series
          (hf.subst (changeUpper k (fun _ ↦ Y)))
  exact tally_gates (F 0 true) (F 0 false) (F (column k P v i).1 false)
    (hh _ _) (hh _ _) (hh _ _)

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
