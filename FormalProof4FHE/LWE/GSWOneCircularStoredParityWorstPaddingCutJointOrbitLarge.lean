import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitForce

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

theorem exact_order (hk : 1 ≤ k) (m : ℕ) (hm : 2^m ≤ Fintype.card (Offset)) :
    ∃ K : AddSubgroup (Offset), Fintype.card K = 2^m := by
  induction m with
  | zero => exact ⟨⊥,by simp⟩
  | succ m ih =>
    have hlt : 2^m < Fintype.card (Offset) :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)) hm
    obtain ⟨K,hk'⟩ := ih hlt.le
    have hx : ∃ v : Offset, v ∉ K := by
      by_contra! ht
      have hc := Fintype.card_le_of_injective (fun v : Offset ↦ (⟨v,ht v⟩ : K))
        (by intro x y h; exact congrArg Subtype.val h)
      omega
    obtain ⟨v,hv⟩ := hx
    obtain ⟨i,_,hn,hd⟩ := last_digit k K v hk hv
    refine ⟨extend K _ hd,?_⟩
    rw [(double K (fun _ ↦ 0) _ hd hn).1,hk',pow_succ,mul_comm]

theorem many_offsets (hk : 3 ≤ k) : 2^k ≤ Fintype.card (Offset) := by
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k (by omega)]
    rfl
  have ht := many_edges k hk
  rw [Fintype.card_fun,ZMod.card,hr,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (b := upperLength k)
  · unfold upperLength
    omega
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem available_large (M : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∃ K : AddSubgroup (Edge i → ZMod (radixSize i)),
      M.eval i < Fintype.card K ∧ Fintype.card K ≤ (2*(M+1)).eval i := by
  filter_upwards [eventually_polynomial_lt (2*(M+1)),Filter.eventually_ge_atTop 3] with i hi' hk
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat] at hi' ⊢
  let n := M.eval i + 1
  have hu : 2^(Nat.log 2 n + 1) ≤ 2*n := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by unfold n; omega))
  obtain ⟨K,hK⟩ := exact_order i (by omega) _ (hu.trans (hi'.le.trans (many_offsets i hk)))
  refine ⟨K,?_⟩
  rw [hK]
  exact ⟨lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self Nat.one_lt_two n),hu⟩

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
