import FormalProof4FHE.LWE.GSWOneCircularUniformChargeCircuit

/-! # Growth of the certificate bound at polylogarithmic depth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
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
open FreeSet (rounds)
open PrecisionBudget (span)

/-! ## Polynomial cost for an arbitrary inverse-power target -/

noncomputable def price (b D : ℕ) (q ρ δ : ℝ) :=
  (2^D-1)*δ + ((2*D*q)^D + (4*D*b)^D*(ρ + b*δ))

def steps (a i : ℕ) := (a+1)*(span i+1) / rounds i + 1

def degree (a c : ℕ) := (2*c+4)*(2*(a+1)+1)

noncomputable def allowance (i : ℕ) := 1 / (span i:ℝ)^2

section
variable (k : ℕ)
local notation "L" => span k
local notation "R" => rounds k
local notation "K" => (k+1)

theorem length {a : ℕ} (hr : 4*(a+1)+2 ≤ R) :
    1 ≤ steps a k ∧ 2*steps a k ≤ L ∧
    (a+1)*(L+1) ≤ R*steps a k ∧ R*steps a k ≤ (2*(a+1)+1)*L := by
  have hl : R ≤ L := Nat.log_le_self _ _
  have h₁ : 0 < R := by omega
  have hu : R*steps a k ≤ (2*(a+1)+1)*L := by
    unfold steps
    rw [Nat.mul_succ]
    refine le_trans (Nat.add_le_add (Nat.mul_div_le _ _) hl) ?_
    nlinarith only [Nat.mul_le_mul_left (a+1) (show L+1 ≤ 2*L by omega)]
  refine ⟨Nat.le_add_left _ _,?_,?_,hu⟩
  · apply le_of_mul_le_mul_left _ h₁
    have he : 2*(2*(a+1)+1) ≤ R := by omega
    exact (show R*(2*steps a k) ≤ 2*((2*(a+1)+1)*L) by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hu).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he)
  · unfold steps
    exact (Nat.lt_mul_div_succ _ h₁).le

theorem amplification {a b c : ℕ} (hr : 4*(a+1)+2 ≤ R) (hb : b ≤ L^c) :
    (4*steps a k*b)^(steps a k) ≤ K^degree a c := by
  obtain ⟨_,hd,_,hh⟩ := length k hr
  have hl : L ≤ 2^(R+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hx : 4*steps a k*b ≤ 2^((2*c+4)*R) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 4
      ((show steps a k ≤ L by omega).trans hl)) (hb.trans (Nat.pow_le_pow_left hl c))).trans ?_
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have ht := Nat.mul_le_mul_left c (show R+1 ≤ 2*R by omega)
    nlinarith
  refine (Nat.pow_le_pow_left hx _).trans ?_
  rw [← pow_mul,mul_assoc]
  refine (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hh)).trans ?_
  rw [← mul_assoc, mul_comm _ L,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _

theorem decay {a : ℕ} (hr : 4*(a+1)+2 ≤ R) :
    (2*steps a k*allowance k)^(steps a k) ≤ 1/(K:ℝ)^(a+1) := by
  obtain ⟨_,hd,hl,_⟩ := length k hr
  have hu : R ≤ L := Nat.log_le_self _ _
  have hp : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h : (2:ℝ)*steps a k*allowance k ≤ 1/L := by
    have ht : (2:ℝ)*steps a k ≤ L := by exact_mod_cast hd
    unfold allowance
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hp,one_mul,sq]
    exact mul_le_mul_of_nonneg_right ht hp.le
  refine (pow_le_pow_left₀ (by unfold allowance; positivity) h _).trans ?_
  rw [div_pow,one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have ht : K^(a+1) ≤ L^steps a k := by
    have he : K ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
    refine (Nat.pow_le_pow_left he _).trans ?_
    rw [← pow_mul,mul_comm (L+1)]
    refine (Nat.pow_le_pow_right (by decide) hl).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : L ≠ 0)) _
  exact_mod_cast ht

end

noncomputable def overhead (a c i : ℕ) (ρ δ : ℝ) :=
  ((i+1:ℕ):ℝ)*δ + ((i+1:ℕ):ℝ)^(degree a c)*(ρ + ((i+1:ℕ):ℝ)^c*δ)

section
variable (k : ℕ)
local notation "L" => span k
local notation "R" => rounds k
local notation "K" => (k+1)

theorem price_le {a b c : ℕ} (hr : 4*(a+1)+2 ≤ R) (hb : b ≤ L^c)
    {ρ δ : ℝ} (hg : 0 ≤ ρ) (he : 0 ≤ δ) :
    price b (steps a k) (allowance k) ρ δ ≤ 1/(K:ℝ)^(a+1) + overhead a c k ρ δ := by
  have hu : L ≤ K := Nat.log_le_self _ _
  have hd : 2 ^ steps a k ≤ K :=
    (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (length k hr).2.1)).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k))
  have hx : (2:ℝ)^steps a k - 1 ≤ ((K:ℕ):ℝ) :=
    (sub_le_self _ zero_le_one).trans (by exact_mod_cast hd)
  have hy : (b:ℝ) ≤ ((K:ℕ):ℝ)^c := by
    exact_mod_cast hb.trans (Nat.pow_le_pow_left hu c)
  unfold price overhead
  rw [add_left_comm]
  refine add_le_add (decay k hr) (add_le_add (mul_le_mul_of_nonneg_right hx he) ?_)
  exact mul_le_mul (by exact_mod_cast amplification k hr hb)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy he)) (by positivity) (by positivity)

end

/-! ## Negligibility at every requested power -/

section

theorem overhead_small (a c : ℕ) {ρ δ : ℕ → ℝ}
    (hr : negligible (fun i ↦ ENNReal.ofReal (ρ i)))
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (overhead a c i (ρ i) (δ i))) := by
  let X : Polynomial ℕ := Polynomial.X + 1
  simpa only [overhead,X,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_pow] using negligible_ofReal_add (scaled X hd)
      (scaled (X^degree a c) (negligible_ofReal_add hr (scaled (X^c) hd)))

theorem criterion {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (u : ℕ → ℕ → ℝ) (hu : ∀ a i, 0 ≤ u a i)
    (hn : ∀ a, negligible (fun i ↦ ENNReal.ofReal (u a i)))
    (h : ∀ a, ∀ᶠ i in atTop, f i ≤ 1/(i+1:ℝ)^(a+1) + u a i) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  apply (negligible_ofReal_iff hf).mpr
  intro a
  have ht := (negligible_ofReal_iff (hu a)).mp (hn a) a
  have hc := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add ht
  rw [zero_add] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hc (Eventually.of_forall fun i ↦ mul_nonneg (by positivity) (hf i)) ?_
  filter_upwards [h a,eventually_ge_atTop 1] with i hi hp
  have hx : (1:ℝ)/(i+1:ℝ)^(a+1) ≤ 1/(i:ℝ)^(a+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith) _)
  have he := mul_le_mul_of_nonneg_left (hi.trans (add_le_add hx le_rfl))
    (by positivity : (0:ℝ) ≤ (i:ℝ)^a)
  rw [mul_add,show (i:ℝ)^a * (1/(i:ℝ)^(a+1)) = 1/(i:ℝ) by rw [pow_succ]; field_simp] at he
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformCharge
