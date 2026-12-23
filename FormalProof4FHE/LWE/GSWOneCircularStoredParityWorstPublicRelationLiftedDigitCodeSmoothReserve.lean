import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothWindow

/-! # A negligible shift bound below the full syndrome length -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

def reserve := scale k ^ 2 * (size k - 1) + 2*k

theorem reserve_length : reserve k + (k^2 + 1) = scale k ^ 5 := by
  have hd : 1 ≤ size k := Nat.one_le_pow _ _ (by unfold scale; omega)
  unfold reserve
  rw [Nat.mul_sub,Nat.mul_one]
  have hh := Nat.le_mul_of_pos_right (scale k ^ 2) hd
  have he : scale k ^ 2 * size k = scale k ^ 5 := by unfold size; ring
  have hu : scale k ^ 2 = 2*k + (k^2+1) := by unfold scale; ring
  omega

theorem reserve_card {n : ℕ} (hn : reserve k ≤ n) :
    K * ((M:ℝ)^2) ≤ (2:ℝ)^n := by
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,modulus,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm k 2]
  exact hn

noncomputable def overhead : Polynomial ℕ :=
  let t := Polynomial.X + 1
  let n := 2*t^5
  let E := n*t^4
  (4*E+4*n+1)*(2+2*E)

theorem overhead_eval :
    (overhead.eval k : ℕ) = (4*(B)+4*N+1)*(2+2*(B)) := by
  simp [overhead,narrowPrecision,dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]

theorem arithmetic {n : ℕ} (hn : reserve k ≤ n) (hu : n ≤ N) :
    (2 * (((B):ℝ)+(B)+n*((M:ℝ)+M))+1) *
      (2*K / (2:ℝ)^n + 2 * ((B):ℝ) / (M:ℝ)^2) ≤
        ((overhead.eval k : ℕ):ℝ) * (1/2:ℝ)^k := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have h1 : 2 * (((B):ℝ)+(B)+n*((M:ℝ)+M))+1 ≤
      (4*((B):ℝ)+4*N+1)*(M:ℝ) := by
    have h : (n:ℝ) ≤ N := by exact_mod_cast hu
    nlinarith only [hm,mul_le_mul_of_nonneg_left hm (show 0 ≤ ((B):ℝ) by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (M:ℝ) by positivity)]
  have h2 : 2*K / (2:ℝ)^n ≤ 2 / (M:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (reserve_card k hn) (by norm_num)
  refine (mul_le_mul h1 (add_le_add h2 le_rfl) (by positivity) (by positivity)).trans_eq ?_
  rw [overhead_eval]
  push_cast
  rw [div_pow]
  field_simp
  rw [one_pow]

noncomputable def slack := Real.sqrt (((overhead.eval k : ℕ):ℝ) * (1/2:ℝ)^k)

theorem slack_negligible : negligible (fun i ↦ ENNReal.ofReal (slack i)) :=
  root_small (scaled overhead DiscreteGaussianTail.half_pow_negligible)

theorem reserve_gap {n : ℕ} (hn : reserve k ≤ n) (hu : n ≤ N)
    (e : Prediction.Bits n → R) (b : Y) (z : ℤ)
    (F : ((Fin n → Y) × (Fin n → Fin (M) × Fin (M))) → (Y) × R → ℝ)
    (hf : ∀ w y, |F w y| ≤ 1)
    (he : ∀ s, ∃ l : ℤ, (l:R) = e s ∧ l.natAbs ≤ B) (hz : z.natAbs ≤ B) :
    |gap e (b,(z:R)) F| ≤ slack k := by
  have hm : M ≤ modulus k := by
    unfold modulus
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_succ k).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine (bounded_gap hm e b z F hf he hz).trans ?_
  rw [Nat.cast_mul N (narrowPrecision k)]
  exact arithmetic k hn hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
