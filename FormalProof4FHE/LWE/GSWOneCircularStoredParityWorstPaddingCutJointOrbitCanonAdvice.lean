import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonDispersion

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
variable {m : ℕ}
variable (B : Fin m → ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)

noncomputable def approximate (d : ℕ) (a : Offset) :=
  𝔼 y : Sample k (carryMod k) (rootRadius k), 𝔼 A : ShortMasks k D,
    let X := coarseView k (coarseUnit k) (y.1,A) y.2.1 (integerBox k (rootRadius k) y.2.2)
    flag (∃ j, weight k (Blur.Binary.flip k (B j (upperTranslate k X a)) y.2.1) ≤ d)

theorem approximate_le (d : ℕ) (a : Offset) :
    approximate k B d a ≤ ∑ j, ∑ z ∈ ball k d, shifted k (repair k (B j) z) a := by
  unfold approximate shifted win
  simp only [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro y _
  apply Finset.expect_le_expect
  intro A _
  let X := coarseView k (coarseUnit k) (y.1,A) y.2.1 (integerBox k (rootRadius k) y.2.2)
  unfold flag
  split
  next he =>
    obtain ⟨j,hj⟩ := he
    let t := B j (upperTranslate k X a)
    let z := Blur.Binary.flip k t y.2.1
    have hz : z ∈ ball k d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) hz)
    have hr : repair k (B j) z (upperTranslate k X a) = y.2.1 :=
      (Blur.Binary.flip k t).apply_symm_apply y.2.1
    exact le_of_eq (ite_eq_left hr).symm
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

noncomputable def advised (d : ℕ) (p : Pairing k) (c : Offset) :=
  𝔼 r : Tape, approximate k B d (shift k p (draw k r) + c)

theorem advised_bound (hl : Hard dimension) (P R : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (B : Fin (R.eval i) →
          ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ j o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ B j X o} (P.eval i)) →
        ∀ p : Pairing i, 4 * Amplify.dim i ≤ p.left.card → ∀ c, advised i B d p c ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := noisy_bound hl (P+1)
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,scaled (R*(size+1)^d) hm,?_⟩
  filter_upwards [h] with i hi'
  intro G hg p hp c
  unfold advised
  refine le_trans (Finset.expect_le_expect (fun r _ ↦ approximate_le i G d (shift i p (draw i r)+c))) ?_
  simp only [Finset.expect_sum_comm]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    Finset.sum_le_sum (s := ball i d) (fun z _ ↦
      (hi' _ (repair_gates i (G j) P (hg j) z) p hp c).trans (le_max_left _ 0)))
  simp only [noisy,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at ht
  refine ht.trans ?_
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,size_eq,
    Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ball_bound i d) (le_max_right _ _)) (by positivity)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
