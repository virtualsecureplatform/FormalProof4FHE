import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointBundle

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

/-! # A fixed whole-secret circuit from the four-row sensitivity argument -/

noncomputable def lossFactor := divisorBudget * listBudget

def ExactReader (J : Polynomial ℕ) (f : (Tr) → Bool) (v : Offset) :=
  ∃ m, 2^m ≤ listBudget.eval k ∧ ∃ c : Offset, ∃ w, ∃ r, ∃ g,
    let G := readers k m v c w f r
    Builds Src (wires k G) ((price J).eval k) ∧
    (∀ i, Builds Src {fun X ↦ G g X i} ((price J).eval k)) ∧
    1 < ((lossFactor.eval k : ℕ):ℝ) * win k (G g)

private theorem anyWin_readers (m : ℕ) (v c : Offset) (w : Fin N → Fin m → Bool)
    (f : (Tr) → Bool) (r : Fin (2^m) → (Fin m → Z) × Z) :
    recovery k (parity k m) v c 2 w f (parityMenu k m)
      (coarseUnit k) (rootRadius k) r = anyWin k (readers k m v c w f r) := by
  unfold recovery anyWin
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro A _
  rfl

attribute [local irreducible] win anyWin recovery

theorem extract (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (hr : Recoverable k f)
    (p : Pairing k) (B : Vertices) (hb : B ⊆ p.left) (hc : 4 * Amplify.dim k ≤ B.card) :
    ∃ j ∈ B ×ˢ B, j.1 < j.2 ∧ ∃ i < upperLength k,
      ExactReader k J f (scaledOffset k (pulse k p j 1) (2^i)) := by
  let n := (B ×ˢ B).card
  let m := labels k n
  have hn : n ≤ N*N := by
    have ht := Finset.card_le_univ B
    rw [Fintype.card_fin] at ht
    rw [show n = B.card*B.card from Finset.card_product _ _]
    exact Nat.mul_le_mul ht ht
  have hm := length_le k n hn
  obtain ⟨j,hj,hlt,i,hi',c,w,r,ha⟩ := hr p B hb hc
  let v := scaledOffset k (pulse k p j 1) (2^i)
  let G := readers k m v c w f r
  rw [anyWin_readers] at ha
  obtain ⟨g,hg⟩ := select_one k G
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hg
  have hw := compile_list k hk J f hf m hm v c w r
  refine ⟨j,hj,hlt,i,hi',m,hm,c,w,r,g,hw,?_,?_⟩
  · intro o
    have ht : Builds Src {fun X ↦ G g X o} ((price J).eval k + 0) :=
      hw.series (Builds.wires (Set.singleton_subset_iff.mpr ⟨(g,o),rfl⟩))
    exact ht
  have hd : 0 < (denominator k n:ℝ) := by
    have := limit_pos n
    unfold denominator
    positivity
  have hh := (div_lt_iff₀ hd).mp (ha.trans_le hg)
  have hp : 0 ≤ win k (G g) := by
    unfold win
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  rw [lossFactor,Polynomial.eval_mul,Nat.cast_mul]
  rw [mul_comm,← mul_assoc] at hh
  refine hh.trans_le ?_
  apply mul_le_mul_of_nonneg_right _ hp
  exact_mod_cast Nat.mul_le_mul (divisor_le k n hn) hm

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
