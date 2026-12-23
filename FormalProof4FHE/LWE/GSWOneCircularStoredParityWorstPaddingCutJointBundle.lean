import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointPrice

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

/-! # Computing all candidates with one circuit -/

def wires {γ : Type} (G : γ → (Tr) → Secret k) :=
  Set.range (fun j : γ × Fin N ↦ fun X ↦ G j.1 X j.2)

noncomputable def readers (m : ℕ) (v c : Offset) (w : Fin N → Fin m → Bool)
    (f : (Tr) → Bool) (r : Fin (2^m) → (Fin m → Z) × Z) :=
  fun g ↦ candidate k (parity k m) v c 2 w (parityMenu k m g) f r

theorem compile_list (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (m : ℕ) (hm : 2^m ≤ listBudget.eval k)
    (v c : Offset) (w : Fin N → Fin m → Bool) (r : Fin (2^m) → (Fin m → Z) × Z) :
    Builds Src (wires k (readers k m v c w f r)) ((price J).eval k) := by
  have h := bank (fun j : (Fin m → Bool) × Fin N ↦ fun X ↦ readers k m v c w f r j.1 X j.2)
    (fun j ↦ compile_bit k hk J f hf (parity k m) v c 2 w (parityMenu k m j.1) r j.2)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  exact h.budget (price_le k J _ hm)

noncomputable def win (G : (Tr) → Secret k) :=
  𝔼 y : Sample k (carryMod k) (rootRadius k), 𝔼 A : ShortMasks k D,
    flag (G (coarseView k (coarseUnit k) (y.1,A) y.2.1 (integerBox k (rootRadius k) y.2.2)) = y.2.1)

noncomputable def anyWin {γ : Type} (G : γ → (Tr) → Secret k) :=
  𝔼 y : Sample k (carryMod k) (rootRadius k), 𝔼 A : ShortMasks k D,
    flag (∃ g, G g (coarseView k (coarseUnit k) (y.1,A) y.2.1
      (integerBox k (rootRadius k) y.2.2)) = y.2.1)

theorem select_one {γ : Type} [Fintype γ] [Nonempty γ] (G : γ → (Tr) → Secret k) :
    ∃ g, anyWin k G ≤ (Fintype.card γ:ℝ) * win k (G g) := by
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ (fun i ↦ win k (G i)) Finset.univ_nonempty
  refine ⟨g,le_trans (b := ∑ i, win k (G i)) ?_ ?_⟩
  · unfold win anyWin
    simp only [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro y _
    apply Finset.expect_le_expect
    intro A _
    unfold flag
    split
    next he =>
      obtain ⟨i,hi'⟩ := he
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ i))
      rw [ite_eq_left hi']
    exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num
  simpa using Finset.sum_le_sum hg

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
