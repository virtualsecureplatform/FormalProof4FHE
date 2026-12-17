import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyRate

/-! # Entropy for sample expansion at the square-root index -/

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



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

theorem capacity (h : k+1 ≤ (ℓ+1)^2) :
    width ℓ * (N+1) + 2*ℓ ≤ M := by
  have hh : N ≤ 2*(ℓ+1)^10 := by
    rw [dim_formula,show 10 = 2*5 by rfl,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  have ht : 4*(ℓ+1)^12 ≤ count ℓ := by
    change _ ≤ publicSamples ℓ + dimension ℓ * ((dimension ℓ + 1) * (ℓ+1)^2)
    rw [dim_formula]
    calc
      _ = 2*(ℓ+1)^5 * (2*(ℓ+1)^5 * (ℓ+1)^2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
        (Nat.le_add_left _ _)
  have hs : width ℓ * (N+1) ≤ 4*(ℓ+1)^12 := by
    have hx : N+1 ≤ 4*(ℓ+1)^10 := by
      have : 0 < (ℓ+1)^10 := by positivity
      omega
    exact (Nat.mul_le_mul_left ((ℓ+1)^2) hx).trans (by ring_nf; exact le_rfl)
  have : ℓ+1 ≤ (ℓ+1)^12 := Nat.le_self_pow (by decide) _
  omega

noncomputable def fee (i : ℕ) :=
  ((dimension i * dimension i : ℕ) : ℝ) * (1/2 : ℝ) ^ atRoot i

theorem fee_small : negligible (fun i ↦ ENNReal.ofReal (fee i)) := by
  simpa only [fee,Polynomial.eval_mul,size_eq] using
    scaled (size * size) (index_negligible DiscreteGaussianTail.half_pow_negligible)

theorem cost_bound {g : ℕ} (hg : g ≤ modulus (atRoot k) ^ (N+1)) :
    Recycle.cost (count (atRoot k)+count (atRoot k)) E₀ g ≤ fee k := by
  let l := atRoot k
  have ht : k+1 ≤ (l+1)^2 := by
    have := square_bound k
    exact le_trans (by omega : k+1 ≤ atRoot k ^ 2) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hh : g * 2^(2*l) ≤ 2^(count l + count l) := by
    refine (Nat.mul_le_mul_right _ hg).trans ?_
    rw [show modulus (atRoot k) = 2^width l by unfold modulus width; rfl]
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (capacity k ht)
  have hu : (g:ℝ) * (2:ℝ)^(2*l) ≤ 2^(count l + count l) := by exact_mod_cast hh
  unfold fee Recycle.cost
  refine mul_le_mul (by exact_mod_cast edge_bound k) ?_ (by positivity) (by positivity)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm (atRoot k) 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

theorem mask_fee : maskLoss k (atRoot k) ≤ fee k := by
  apply cost_bound
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _)

theorem full_fee : fullLoss k (atRoot k) ≤ fee k := by
  apply cost_bound
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ]

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
