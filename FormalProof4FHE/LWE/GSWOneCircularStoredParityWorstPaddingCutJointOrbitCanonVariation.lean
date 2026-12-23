import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonNoise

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
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

def repair (z : Secret k) (X : Tr) : Secret k := fun o ↦ G X o ^^ z o

theorem repair_gates (P : Polynomial ℕ) (hg : ∀ o, Builds Src {fun X ↦ G X o} (P.eval k))
    (z : Secret k) (o : Fin N) :
    Builds Src {fun X ↦ repair k G z X o} ((P+1).eval k) := by
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact combine (hg o) (Builds.constant Src (z o)) (fun a b ↦ a ^^ b)

def delta (X : Tr) (a : Offset) : Secret k :=
  fun i ↦ G (upperTranslate k X a) i ^^ G X i

noncomputable def joint (S : Finset (Secret k)) (a : Offset) :=
  𝔼 y : Sample k (carryMod k) (rootRadius k), 𝔼 A : ShortMasks k D,
    let X := coarseView k (coarseUnit k) (y.1,A) y.2.1 (integerBox k (rootRadius k) y.2.2)
    flag (G X = y.2.1 ∧ delta k G X a ∈ S)

theorem cover_joint (S : Finset (Secret k)) (a : Offset) :
    joint k G S a ≤ ∑ z ∈ S, shifted k (repair k G z) a := by
  unfold joint shifted win
  simp only [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro y _
  apply Finset.expect_le_expect
  intro A _
  let X := coarseView k (coarseUnit k) (y.1,A) y.2.1 (integerBox k (rootRadius k) y.2.2)
  unfold flag
  split
  next he =>
    obtain ⟨hc,hm⟩ := he
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) hm)
    have hr : repair k G (delta k G X a) (upperTranslate k X a) = y.2.1 := by
      rw [← hc]
      funext i
      simp [repair,delta,X]
    exact le_of_eq (ite_eq_left hr).symm
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

noncomputable def variation (p : Pairing k) (c : Offset) (S : Finset (Secret k)) :=
  𝔼 r : Tape, joint k G S (shift k p (draw k r) + c)

theorem variation_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ G X o} (P.eval i)) →
        ∀ p : Pairing i, 4 * Amplify.dim i ≤ p.left.card → ∀ c S,
          variation i G p c S ≤ (S.card:ℝ) * ε i := by
  obtain ⟨ε,hε,h⟩ := noisy_bound hl (P+1)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro B hb p hp c S
  unfold variation
  refine le_trans (Finset.expect_le_expect (fun r _ ↦ cover_joint i B S (shift i p (draw i r)+c))) ?_
  rw [Finset.expect_sum_comm]
  simpa only [noisy,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := S) (fun z _ ↦ hi' _ (repair_gates i B P hb z) p hp c)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
