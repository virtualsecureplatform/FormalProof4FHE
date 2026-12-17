import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonReveal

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
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (constant)
def scoreTest (P : Vertices) (g : (Tr) → Secret k) (c : Bool) (t : ℕ) (s : Secret k) (X : Tr) :=
  decide (t ≤ hitCount k P s (fun i ↦ g X i ^^ c))

set_option maxHeartbeats 600000 in
theorem score_gates (P : Finset (Fin N)) (g : (Tr) → Secret k) (c : Bool) (t : ℕ)
    (J : Polynomial ℕ) (hg : ∀ o, Builds (Src) {fun X ↦ g X o} (J.eval k))
    (hk : N < Q₀) (s : Secret k) :
    Builds (Src) {scoreTest k P g c t s} ((hitBudget J).eval k) := by
  have hq : Q₀ = 2^((k+1)^2) := by unfold modulus; rfl
  have h (i : Fin N) := combine (hg i) (Builds.constant (Src) (s i))
    (fun a b ↦ decide (b = (a ^^ c)))
  have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ IntervalCover.Circuit.Gates.Validation.select (h i) (constant (1:ZMod Q₀))) P
  have ht := IntervalCover.Circuit.Gates.Validation.threshold hq hv t
  have hp := Finset.card_le_univ P
  rw [Fintype.card_fin] at hp
  have he : scoreTest k P g c t s = fun X ↦ decide
      (t ≤ (∑ i ∈ P, if decide (s i = (g X i ^^ c)) then (1:ZMod Q₀) else 0).val) := by
    funext X
    rw [hit_word k P s (fun i ↦ g X i ^^ c) hk]
    rfl
  rw [he]
  simp only [hitBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,size_eq]
  exact ht.budget (Nat.add_le_add (Nat.mul_le_mul_right _ hp) le_rfl)


variable (q' : Pairing k) (P : Finset (Fin (dimension k)))
variable (g : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (b' : Bool) (t : ℕ)

theorem exact_score (hd : Disjoint P (zone k q')) (s : Secret k) (X : Tr) :
    scoreTest k P g b' t (readProfile k (profile k q' s)) X =
      scoreTest k P g b' t s X := by
  unfold scoreTest hitCount
  congr 2
  apply Finset.sum_congr rfl
  intro i hi'
  rw [read_exterior k q' s i (Finset.disjoint_left.mp hd hi')]

theorem ideal_score (hd : Disjoint P (zone k q')) (ht : rareThreshold k P.card t) :
    ideal k q' (fun z ↦ scoreTest k P g b' t (readProfile k z)) ≤ Real.exp (-(k+1:ℝ)) := by
  unfold ideal density
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro X _
  simp only [exact_score k q' P g b' t hd]
  simp only [scoreTest,decide_eq_true_eq]
  exact hit_tail k P _ _ ht

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
