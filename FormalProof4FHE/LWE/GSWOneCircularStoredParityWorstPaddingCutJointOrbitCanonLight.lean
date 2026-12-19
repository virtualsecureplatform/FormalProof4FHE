import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCanonWeight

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
local notation "Perms" => Equiv.Perm (Fin N)
variable (G : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Secret k)
variable (S : Finset (Fin (dimension k))) (d' : ℝ)

def Light (X : Tr) :=
  ∃ w : Edge k → ℝ, (∀ j, 0 ≤ w j) ∧
    2 * pairs (widthOfRegion k) * (∑ j, w j) ≤ pairs N * d' ∧
    ∀ V : Vertices, ∀ a : Offset, Supported k V a →
      ∀ t : Secret k, (hitCount k S t (G X) : ℝ) ≤
        hitCount k S t (G (upperTranslate k X a)) + loadOn k w V

def strong (s : Secret k) (X : Tr) :=
  (S.card : ℝ) + 4*d' ≤ 2*(hitCount k S s (G X) : ℝ)

noncomputable def event (s : Secret k) (X : Tr) :=
  flag (∃ w : Edge k → ℝ, (∀ j, 0 ≤ w j) ∧
    2 * pairs (widthOfRegion k) * (∑ j, w j) ≤ pairs N * d' ∧
    ∀ V : Vertices, ∀ a : Offset, Supported k V a →
      (S.card:ℝ) + 4*d' ≤ 2*((hitCount k S s (G (upperTranslate k X a)):ℝ) + loadOn k w V))

theorem protected_le (s : Secret k) (X : Tr) :
    flag (strong k G S d' s X ∧ Light k G S d' X) ≤ event k G S d' s X := by
  unfold event flag
  split
  next he =>
    obtain ⟨hs,w,hw,hc,hl⟩ := he
    exact le_of_eq (ite_eq_left ⟨w,hw,hc,fun V a ha ↦ hs.trans
      (mul_le_mul_of_nonneg_left (hl V a ha s) (by norm_num))⟩).symm
  split <;> norm_num

theorem drop_cost {m b d z : ℝ} (hd : 0 < d) (ht : m*(k+1) ≤ d^2)
    (ha : m + 4*d ≤ 2*(b+z)) (hz : 0 ≤ z) :
    d ≤ z + d * flag (4*m*(k+1) ≤ (2*b-m)^2) := by
  unfold flag
  split
  · linarith
  next hn =>
    rw [mul_zero,add_zero]
    by_contra! h
    have : 2*d ≤ 2*b-m := by linarith
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ 2*d)
      (by linarith : 0 ≤ 2*b-m) |>.mpr this]

theorem pointwise (hn : 2 ≤ N) (hd : 0 < d') (ht : (S.card:ℝ)*(k+1) ≤ d'^2)
    (U : Vertices) (hu : U.card = widthOfRegion k) (p : Perms → Pairing k)
    (hz : ∀ σ, zone k (p σ) ⊆ region k U σ) (s : Secret k) (X : Tr) (r : Tape) :
    event k G S d' s X ≤ 2 * 𝔼 σ : Perms, flag
      (atypical k S.card (hitCount k S s (G (upperTranslate k X (shift k (p σ) (draw k r) + 0))))) := by
  unfold event flag
  split
  next he =>
    obtain ⟨w,hw,hc,hl⟩ := he
    have hp : 0 < pairs N := by
      unfold pairs
      have : 0 < N-1 := by omega
      positivity
    have hm : 2 * (𝔼 σ : Perms, loadOn k w (region k U σ)) ≤ d' := by
      apply le_of_mul_le_mul_left _ hp
      rw [mul_left_comm,mean_load,hu,← mul_assoc]
      exact hc
    have hh (σ : Perms) := drop_cost k hd ht
      (hl _ _ (supported_shift k (p σ) _ (hz σ) r))
      (by exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (by unfold flag; split <;> norm_num))
    have hx := Finset.le_expect Finset.univ_nonempty (fun σ _ ↦ hh σ)
    rw [Finset.expect_add_distrib,← Finset.mul_expect] at hx
    apply le_of_mul_le_mul_left _ hd
    unfold atypical flag at *
    linarith only [hm,hx]
  exact mul_nonneg (by norm_num) (Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
