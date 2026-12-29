import FormalProof4FHE.LWE.GSWOneCircularPhaseTensorLabeled

/-! # Pricing clipping and the terms with many residuals -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open PhaseTensor (totalCost)

/-! ## Bounding the number of tests in the phase estimate -/

section

variable {K b n m : ℕ}

theorem lower (hk : 16 ≤ K) : 4 ≤ Nat.sqrt K ∧ (Nat.sqrt K)^2 ≤ K ∧ K ≤ (Nat.sqrt K)^3 := by
  have hh : 4 ≤ Nat.sqrt K := Nat.le_sqrt.mpr hk
  refine ⟨hh,by rw [sq]; exact Nat.le_sqrt.mp le_rfl,(Nat.lt_succ_sqrt' _).le.trans ?_⟩
  have he : Nat.sqrt K + 1 ≤ 2 * Nat.sqrt K := by omega
  refine (Nat.pow_le_pow_left he 2).trans ?_
  rw [mul_pow,pow_succ' (Nat.sqrt K) 2]
  exact Nat.mul_le_mul_right _ hh

def exponent (b m : ℕ) := (12*m+1)*(14*b)^2 + (4*m+2)

theorem exponential_budget (hh : b^2 ≤ K) (hm : 1 ≤ m) (hk : 10000000000*m ≤ K) :
    14400 * (14*b)^2 * (K * exponent b m) ≤ 2 * K^4 := by
  have hp : 1 ≤ K := by omega
  have hd : (14*b)^2 ≤ 196*K := by rw [mul_pow]; omega
  have he : exponent b m ≤ 3000*m*K := by
    have hv : 4*m+2 ≤ 6*m*K :=
      le_trans (by omega : 4*m+2 ≤ 6*m) (Nat.le_mul_of_pos_right _ hp)
    calc
      _ ≤ (13*m)*(196*K) + 6*m*K :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) hd) hv
      _ ≤ _ := by nlinarith
  calc
    _ ≤ 14400*(196*K)*(K*(3000*m*K)) := by gcongr
    _ = (8467200000*m)*K^3 := by ring
    _ ≤ (2*K)*K^3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem counting (hn : n ≤ K) (hk : 8 ≤ K) (b m : ℕ) :
    K^(4*m) * (n * (2 * (2 * (2 * (K^m)^12))^((14*b)^2))) ≤ K^exponent b m := by
  have hj : 2 * n ≤ K^2 := by rw [sq]; gcongr; omega
  have hb : 2 * (2 * (K^m)^12) ≤ K^(12*m+1) := by
    rw [pow_succ' K (12*m),Nat.mul_comm 12 m,pow_mul]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = (2 * (2 * (K^m)^12))^((14*b)^2) * (K^(4*m) * (2*n)) := by ring
    _ ≤ (K^(12*m+1))^((14*b)^2) * (K^(4*m) * K^2) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add,exponent]

theorem small_exp {A x B y : ℕ} (hb : 0 < B)
    (hc : A ≤ x^y) (he : B*(x*y) ≤ 2*x^4) :
    (A:ℝ) * Real.exp (-(2*(x:ℝ)^4)/B) ≤ 1 := by
  have ha : (A:ℝ) ≤ (x:ℝ)^y := by exact_mod_cast hc
  have h : (x:ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hn : 0 < (B:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right
    (ha.trans (pow_le_pow_left₀ (by positivity) h y)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  have hu : (B:ℝ) * (x*y:ℝ) ≤ 2*(x:ℝ)^4 := by exact_mod_cast he
  field_simp
  linarith

end

/-! ## Charging a full set of overlap labels -/

section
variable {K b n m : ℕ}

theorem many_tested (hn : n ≤ K) (hb : 1 ≤ b) (hh : b^2 ≤ K) (hm : 1 ≤ m)
    (hk : 10000000000*m ≤ K) :
    ((K:ℝ)^m)^4 * PhasePacking.fee n (2*K^4) (14*b) ((K^m)^12) ≤ 1 := by
  have h := small_exp (B := 14400*(14*b)^2) (by positivity)
    (counting hn (by omega) b m) (exponential_budget hh hm hk)
  unfold PhasePacking.fee PhaseClipping.cost PhaseClipping.loss
  push_cast at h ⊢
  rw [mul_comm 4 m,pow_mul] at h
  simpa only [mul_assoc,neg_div] using h

theorem many_terms (hn : 4^n ≤ K^m) (hc : K ≤ b^3) (hK : 1 ≤ K) :
    ((K:ℝ)^m)^4 * totalCost n ((K^m)^12) (36*m) (1/b) ≤ 2 := by
  have ht : (4:ℝ)^n ≤ (K:ℝ)^m := by exact_mod_cast hn
  have h₁ : 1 ≤ (K:ℝ)^m := one_le_pow₀ (by exact_mod_cast hK)
  have h₂ : ((K:ℝ)^m)^12 ≤ (b:ℝ)^(36*m) := by
    have he : (K:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast hc
    rw [← pow_mul, show 36*m = 3*(m*12) by ring, pow_mul (b:ℝ)]
    exact pow_le_pow_left₀ (by positivity) he _
  have hp : 0 < (K:ℝ)^m := by linarith
  have hs : (1/(b:ℝ))^(36*m) ≤ 1 / ((K:ℝ)^m)^12 := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) h₂
  have he : Real.sqrt (1/((K:ℝ)^m)^12 + (1/(b:ℝ))^(36*m)) ≤ 2/((K:ℝ)^m)^6 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(add_le_add le_rfl hs).trans ?_⟩
    rw [div_pow, ← pow_mul _ 6 2]
    rw [← add_div]
    change ((1:ℝ)+1)/((K:ℝ)^m)^12 ≤ 2^2/((K:ℝ)^m)^12
    exact div_le_div_of_nonneg_right (by norm_num : (1:ℝ)+1 ≤ 2^2)
      (show 0 ≤ ((K:ℝ)^m)^12 by positivity)
  unfold totalCost
  push_cast
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul ht he (Real.sqrt_nonneg _) hp.le) (by positivity)).trans ?_
  generalize (K:ℝ)^m = x at hp h₁ ⊢
  field_simp
  linarith

theorem combine {T u v α : ℝ} (ht : 1 ≤ T) (ha : α ≤ T)
    (h₁ : T^4*u ≤ 1) (h₂ : T^4*v ≤ 2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    α*(v+u) ≤ 3*(1/T) := by
  have hp : 0 < T := by linarith
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp,mul_right_comm]
  have hi : α*T ≤ T^4 := by
    calc
      _ ≤ T*T := by gcongr
      _ = T^2 := by rw [sq]
      _ ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  refine (mul_le_mul_of_nonneg_right hi (add_nonneg hv hu)).trans ?_
  linarith only [h₁,h₂]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseBudget
