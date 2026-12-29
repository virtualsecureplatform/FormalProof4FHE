module
public import FormalProof4FHE.HasteBoots.HayateProbeFinding
public import FormalProof4FHE.HasteBoots.HayateHalting

@[expose] public section
/-!
# Cost of the two-oracle finding bound

We count one possible sampler failure and one algebraic test at
every request. The side error is charged separately at each test.
We pay for collisions and log comparison once across the two roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryCosts

open HayateFinding (rate)
open HayateSide (bound)
open HayateConsistency (overhead)
open HayateHalting (Fits)
open HayateCosts (charge total)
open HayateVerifier (wide wide_count)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024

def mult (q : ℕ) : ℝ := 9/8 * (2*q+1)^2
def stop : ℝ := 1/2^318
def cap : ℝ := 2^18 * (stop + 1/2^294) + 6 * (1/2^267)
def role (q : ℕ) : ℝ := mult q * cap + 1/2^159
def combined (q : ℕ) : ℝ := role q + role q + 1/2^310 + overhead

variable {q : ℕ} {ε : ℝ} {bs : List Bool}

theorem charge_pos (i : Fin bs.length) : 0 ≤ charge (wide bs) i := by
  unfold charge
  split <;> positivity

theorem one (hq : q ≤ 2 * (2^64+2^40)) (he : 0 ≤ ε) :
    rate q ε bound ≤ mult q * ε + 1/2^178 := by
  have h : (q : ℝ) ≤ 2 * (2^64+2^40) := by exact_mod_cast hq
  have aux : 9 * (bound * q * (q+1))^2 ≤ 1/2^178 := by
    unfold bound
    calc
      _ ≤ (9:ℝ) * (1/2^221 * (2*(2^64+2^40)) * (2*(2^64+2^40)+1))^2 := by gcongr
      _ ≤ _ := by norm_num
  have sq (a b : ℝ) : (a+b)^2 ≤ 9/8*a^2+9*b^2 := by
    linarith [sq_nonneg (a-8*b)]
  unfold rate
  refine (sq _ _).trans (add_le_add ?_ aux)
  rw [mul_pow,Real.sq_sqrt he,mult,mul_assoc]

theorem per_role (hq : q ≤ 2 * (2^64+2^40)) (fits : Fits bs) :
    ∑ i, (rate q stop bound + rate q (charge (wide bs) i) bound) ≤ role q := by
  have hn : (bs.length : ℝ) ≤ 2^18 := by exact_mod_cast fits.1
  have hw : (bs.count true : ℝ) ≤ 6 := by exact_mod_cast fits.2
  refine (sum_le_sum (fun i _ => add_le_add (one hq (by unfold stop; positivity : 0 ≤ stop))
    (one hq (charge_pos (bs := bs) i)))).trans ?_
  simp only [sum_add_distrib,← mul_sum,total,wide_count,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have small : (bs.length : ℝ) * (stop + 1/2^294) + bs.count true * (1/2^267) ≤ cap := by
    unfold cap stop
    gcongr
  have slack : (bs.length : ℝ) * (1/2^178) * 2 ≤ 1/2^159 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
      (by positivity : (0:ℝ) ≤ 2)).trans (by norm_num)
  unfold role
  linarith [mul_le_mul_of_nonneg_left small (by unfold mult; positivity : 0 ≤ mult q)]

theorem increasing : Monotone combined := by
  intro i j le
  unfold combined role mult cap stop
  gcongr

theorem large (hq : q ≤ 2 * (2^64+2^40)) : combined q ≤ 1/2^131 := by
  refine (increasing hq).trans ?_
  norm_num [combined,role,mult,cap,stop,overhead]

theorem usual (hq : q ≤ 2^64 + 2^40) : combined q ≤ 1/2^133 := by
  refine (increasing hq).trans ?_
  norm_num [combined,role,mult,cap,stop,overhead]

end
end FormalProof4FHE.HasteBoots.HayateQueryCosts
