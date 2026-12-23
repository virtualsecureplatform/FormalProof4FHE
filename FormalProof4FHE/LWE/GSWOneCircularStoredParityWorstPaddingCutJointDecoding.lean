import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointMargin

/-! # Exact joint recovery bound for conditional acceptance functions -/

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
local notation "PairMasks" => ShortMasks k u × (ShortMasks k D × Z)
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

variable {ι β : Type} [AddCommGroup β] [Fintype β] [Fintype ι] [Nonempty ι]
variable (P : Pattern k ι β) (v : Edge k → ZMod (radixSize k))

variable {l : ℕ} [NeZero l]

noncomputable def guess (s : Secret k) (F : Bool → (ShortMasks k D × Z) → ℝ)
    (w : Fin N → ι) (A : (ShortMasks k D × Z)) (r : Fin l → β × Z) : Secret k :=
  choose k (score k P v (F true) w r A) (score k P v (F false) w r A)
    (fun i ↦ score k P v (F (s i)) w r (A + column k P v i))

theorem decoding (s : Secret k) (F : Bool → (ShortMasks k D × Z) → ℝ)
    (hf : ∀ a x, F a x ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ε * ((𝔼 A, F true A) - (𝔼 A, F false A) -
      𝔼 w, 𝔼 A, 𝔼 r : Fin l → β × Z, flag (guess k P v s F w A r = s)) ≤
        ε^2 + cost k ι l := by
  have he (a : Bool) : (𝔼 w, 𝔼 A, 𝔼 r : Fin l → β × Z, score k P v (F a) w r A) =
      𝔼 A, F a A := by
    conv_lhs => arg 2; ext w; rw [Finset.expect_comm]
    simp only [preserve,Finset.expect_const Finset.univ_nonempty]
  rw [← he true,← he false]
  refine le_trans ?_ (add_le_add le_rfl (joint k P v (l := l)
    (fun i ↦ F (s i)) (fun i ↦ hf (s i))))
  simp only [← Finset.expect_sub_distrib,Finset.mul_expect]
  have ha {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
      ε^2 + (𝔼 x, g x) = 𝔼 x, (ε^2 + g x) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [ha]
  apply Finset.expect_le_expect
  intro w _
  rw [ha]
  apply Finset.expect_le_expect
  intro A _
  rw [ha]
  apply Finset.expect_le_expect
  intro r _
  have hh := margin k s (score k P v (F true) w r A) (score k P v (F false) w r A)
    (fun i ↦ score k P v (F (s i)) w r (A + column k P v i))
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (hf true _).2)
    (Finset.expect_nonneg fun _ _ ↦ (hf false _).1) ε hε
  refine hh.trans (le_of_eq (congrArg (fun y ↦ ε^2+y) (Finset.sum_congr rfl ?_)))
  intro i _
  cases h : s i <;> simp [delta]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
