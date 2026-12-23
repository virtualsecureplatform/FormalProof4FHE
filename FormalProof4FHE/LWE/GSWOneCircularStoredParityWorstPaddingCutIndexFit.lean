import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexCompile

/-! # A smaller LWE index with enough samples for every edge -/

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

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


def blockRoot := 2^(Nat.log 2 k / 6 + 1)
def subIndex := (blockRoot k)^5
def hiddenSize := dimension (subIndex k)

theorem root_floor : 2 ≤ blockRoot k := by
  unfold blockRoot
  exact Nat.le_self_pow (by omega) _

theorem root_covers : k+1 ≤ blockRoot k ^ 6 := by
  unfold blockRoot
  rw [← pow_mul]
  exact (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem root_upper (hk : 0 < k) : blockRoot k ^ 6 ≤ 64*k := by
  unfold blockRoot
  rw [← pow_mul, Nat.add_mul, pow_add, mul_comm]
  exact Nat.mul_le_mul_left 64 ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 k / 6 * 6 ≤ Nat.log 2 k by omega)).trans (Nat.pow_log_le_self _ hk.ne'))

theorem root_tends : Tendsto blockRoot atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^6)] with i hi
  by_contra! h
  have := (Nat.pow_le_pow_left h.le 6).trans hi
  exact (Nat.not_succ_le_self i) ((root_covers i).trans this)

theorem sub_tends : Tendsto subIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [root_tends.eventually (eventually_ge_atTop b)] with i hi
  exact hi.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)

theorem sub_below : ∀ᶠ i in atTop, subIndex i ≤ i := by
  filter_upwards [root_tends.eventually (eventually_ge_atTop 64),
    eventually_ge_atTop 1] with i hi hp
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  exact (Nat.mul_le_mul_right (subIndex i) hi).trans (by
    rw [subIndex,← pow_succ']
    exact root_upper i hp)

theorem sub_width_bound : 4*(k+1) ≤ subIndex k ^ 2 := by
  have h : 4 ≤ blockRoot k ^ 4 := le_trans (by decide : 4 ≤ 2^4)
    (Nat.pow_le_pow_left (root_floor k) _)
  refine (Nat.mul_le_mul h (root_covers k)).trans ?_
  rw [← pow_add,subIndex,← pow_mul]

theorem sub_width (hk : 1 ≤ k) : ww ≤ width (subIndex k) := by
  rw [Disclosure.Selective.Counts.high_width k hk]
  unfold width scale
  have h := sub_width_bound k
  exact le_trans (by omega : 2*(k+1)+2*(k+1) ≤ subIndex k ^ 2)
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem dim_formula : N = 2*(k+1)^5 := by
  rw [← size_eq]
  simp [size]

theorem sub_places : Nonempty (Edge k ↪ Fin (count (subIndex k) + count (subIndex k))) := by
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  let i := subIndex k
  have h : (k+1)^10 ≤ (i+1)^12 := by
    refine (Nat.pow_le_pow_left (root_covers k) 10).trans ?_
    rw [← pow_mul,show 6*10 = 5*12 by rfl,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ i) _
  refine he.trans (le_trans ?_ (Nat.le_add_right (count i) (count i)))
  change N*N ≤ publicSamples i + dimension i * ((dimension i + 1) * (i+1)^2)
  rw [dim_formula k,dim_formula i]
  calc
    _ = 4*(k+1)^10 := by ring
    _ ≤ 4*(i+1)^12 := Nat.mul_le_mul_left 4 h
    _ = 2*(i+1)^5 * (2*(i+1)^5 * (i+1)^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
      (Nat.le_add_left _ _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
