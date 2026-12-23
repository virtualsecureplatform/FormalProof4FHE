import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointSimulation

/-! # Public observations and the conditional scores they implement -/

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

noncomputable def observed (r : Fin l → β × Z) (X : PairRows) (H : ShortMasks k D) (a : Bool) :=
  𝔼 i, flag (f (changeUpper k (fun _ ↦ plan k P v c q₀ w U (r i) H a) X) = true)

noncomputable def candidate (r : Fin l → β × Z) (X : PairRows) : Secret k :=
  choose k (observed k P v c q₀ w U f r X 0 true) (observed k P v c q₀ w U f r X 0 false)
    (fun i ↦ observed k P v c q₀ w U f r X (column k P v i).1 false)

noncomputable def test (d : ℕ) (L : ShortMasks k u) (s : Secret k) (e : Edge k → ℤ)
    (b : Bool) (A : ShortMasks k D × Z) :=
  flag (f (upperTranslate k (coarseView k d (L,A.1) s e)
    (translate k v c (amount k P b + q₀*A.2))) = true)

omit [NeZero u] in
theorem score_eq (s : Secret k) (z : β → Z)
    (hz : ∀ a, U a = projection k P w s a + q₀*z a)
    (H : ShortMasks k D) (a b : Bool)
    (hh : ∀ j, dotProduct (binaryEmbed s) (H j) =
      (amount k P a - amount k P b)*v j)
    (r : Fin l → β × Z) (d : ℕ) (L : ShortMasks k u) (A : ShortMasks k D × Z) (e : Edge k → ℤ) :
    observed k P v c q₀ w U f (reroll k z A.2 ∘ r) (coarseView k d (L,A.1) s e) H a =
    score k P v (test k P v c q₀ f d L s e b) w r (A+(H,0)) := by
  apply Finset.expect_congr rfl
  intro i _
  simp only [Function.comp_apply,public_shift k P v c q₀ w U s z hz H a b hh,test]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
