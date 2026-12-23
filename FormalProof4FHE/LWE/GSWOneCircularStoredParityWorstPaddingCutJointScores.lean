import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointMotion

/-! # Expectation and error of sampled acceptance rates -/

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
variable (f : (ShortMasks k (radixSize k) × ZMod (radixSize k)) → ℝ)

noncomputable def score (w : Fin N → ι) (r : Fin l → β × Z) (A : (ShortMasks k D × Z)) :=
  empirical r (fun a ↦ f (A + motion k P v w a))

omit [Fintype β] [Fintype ι] [Nonempty ι] in
theorem preserve (w : Fin N → ι) (r : Fin l → β × Z) :
    (𝔼 A, score k P v f w r A) = 𝔼 A, f A := by
  unfold score empirical
  rw [Finset.expect_comm]
  have he (i : Fin l) : (𝔼 A, f (A + motion k P v w (r i))) = 𝔼 A, f A :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ ↦ rfl)
  simp only [he,Finset.expect_const Finset.univ_nonempty]

omit [Fintype ι] [Nonempty ι] in
theorem estimate (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (w : Fin N → ι) (A B : (ShortMasks k D × Z)) :
    (𝔼 r : Fin l → β × Z, (score k P v f w r A - score k P v f w r B)^2) ≤
      6 / (l:ℝ) + 3 * (line (motion k P v w) f A - line (motion k P v w) f B)^2 := by
  let S := score k P v f w (l := l)
  let U := line (motion k P v w) f
  have hh (x : (ShortMasks k D × Z)) : (𝔼 r, (S r x - U x)^2) ≤ 1 / (l:ℝ) :=
    variance (fun a ↦ f (x + motion k P v w a)) (fun _ ↦ hf _)
  refine le_trans (b := 𝔼 r, (3*((S r A-U A)^2+(S r B-U B)^2) + 3*(U A-U B)^2)) ?_ ?_
  · apply Finset.expect_le_expect
    intro r _
    change (S r A - S r B)^2 ≤ _
    nlinarith [sq_nonneg ((S r A-U A)+(S r B-U B)),
      sq_nonneg ((S r A-U A)-(U A-U B)),sq_nonneg ((S r B-U B)+(U A-U B))]
  rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  change _ ≤ 6 / (l:ℝ) + 3 * (U A-U B)^2
  rw [show 6 / (l:ℝ) = 6 * (1 / (l:ℝ)) by ring]
  linarith [hh A,hh B]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
