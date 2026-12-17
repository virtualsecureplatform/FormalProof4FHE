import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointRecovery

/-! # Splitting a cyclic average into its even and odd parts -/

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

noncomputable def coset (F : Z → ℝ) (a x : Z) := 𝔼 t : Z, F (x+a*t)

theorem periodic (F : Z → ℝ) (a x : Z) :
    coset k F a (x+a) = coset k F a x := by
  apply Fintype.expect_equiv (Equiv.addLeft (1:Z))
  intro t
  change F _ = F (x + a*(1+t))
  ring_nf

theorem halve (F : Z → ℝ) (a x : Z) :
    coset k F (a*2) x + coset k F (a*2) (x+a) = 2 * coset k F a x := by
  let G := fun y ↦ coset k F (a*2) y + coset k F (a*2) (y+a)
  have hp (y) : G (y+a) = G y := by
    unfold G
    rw [show y+a+a = y+a*2 by ring,periodic,add_comm]
  have he (n : ℕ) : G (x+a*n) = G x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,hp,ih]
  have hh (t : Z) : G (x+a*t) = G x := by simpa using he t.val
  have hu (b : Z) : (𝔼 t : Z, coset k F (a*2) (x+a*t+b)) = coset k F a (x+b) := by
    unfold coset
    rw [Finset.expect_comm]
    refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Z)) _)
    apply Finset.expect_congr rfl
    intro u _
    apply Fintype.expect_equiv (Equiv.addRight (2*u))
    intro t
    change F _ = F (x+b + a*(t+2*u))
    ring_nf
  have hz := hu 0
  simp only [add_zero] at hz
  change G x = _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Z)) (G x)]
  conv_lhs => arg 2; ext t; rw [← hh t]
  unfold G
  rw [Finset.expect_add_distrib,hz,hu,periodic,two_mul]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
