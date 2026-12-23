module

public import FormalProof4FHE.TFHE.PBSMassCheck
public import FormalProof4FHE.TFHE.PBSGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# From a finite symmetric mass function to a sub-Gaussian row law

The finite checks imply all the even moment inequalities. Pairing signs
eliminates the odd moments. Termwise comparison of the cosh and exp
series gives the moment generating function bound at every real argument.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Mass

noncomputable section

variable {b k : ℕ} {σ : ℚ} {xs : List ℕ}

theorem weighted_eq (xs : List ℕ) (n start : ℕ) :
    weighted n start xs = (xs.mapIdx fun i w => w * (start+i)^n).sum := by
  induction xs generalizing start with
  | nil => rfl
  | cons w xs ih =>
    simp only [weighted, ih, List.mapIdx_cons, List.sum_cons, Nat.add_zero, Nat.add_assoc,
      Nat.add_comm 1]

theorem moment_sum (xs : List ℕ) (n : ℕ) :
    moment xs n = ∑ i : Fin xs.length, xs.get i * i.val^(2*n) := by
  have h : (xs.mapIdx fun i w => w * i^(2*n)) =
      List.ofFn (fun i : Fin xs.length => xs.get i * i.val^(2*n)) := by
    apply List.ext_getElem <;> simp
  simp only [moment, weighted_eq, Nat.zero_add, h, List.sum_ofFn]

theorem sum_weights (xs : List ℕ) : ∑ i : Fin xs.length, xs.get i = xs.sum := by
  rw [← List.sum_ofFn,List.ofFn_get]

theorem checked_nonempty (ok : check xs b σ k = true) : 0 < xs.sum := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1

theorem moment_bound (ok : check xs b σ k = true) (n : ℕ) :
    (moment xs n:ℝ) ≤ xs.sum * (factor n:ℝ) * ((σ:ℝ) * 2^b)^(2*n) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  induction n with
  | zero => simp [moment_sum, factor]
  | succ n ih =>
    by_cases hn : n < k
    · have h := Rat.cast_le (K := ℝ) |>.mpr (ok.2 (n+1) (by omega))
      unfold variance at h
      simp only [Rat.cast_natCast, Nat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat] at h
      rwa [pow_mul]
    have hc := Rat.cast_le (K := ℝ) |>.mpr ok.1.2
    unfold variance at hc
    push_cast at hc
    have hs (i : Fin xs.length) :
        (i.val:ℝ)^2 ≤ (2*n+1:ℝ) * ((σ:ℝ)*2^b)^2 := by
      refine le_trans ?_ (hc.trans ?_)
      · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show i.val ≤ xs.length-1 by omega)) _
      · gcongr
        omega
    have hv : (moment xs (n+1):ℝ) ≤
        (moment xs n:ℝ) * ((2*n+1:ℝ) * ((σ:ℝ)*2^b)^2) := by
      rw [moment_sum,moment_sum, Nat.cast_sum,Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      push_cast
      rw [Nat.mul_succ,pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs i) (by positivity)
    refine hv.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_)
    rw [factor,Nat.mul_succ,pow_add]
    push_cast
    exact le_of_eq (by ring)

theorem factorial_eq (n : ℕ) :
    (2*n).factorial = factor n * (2^n * n.factorial) := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.factorial_succ,Nat.factorial_succ,ih,
      factor,pow_succ,Nat.factorial_succ]
    ring

/-- Bounding the moment generating function in unnormalized word units
avoids negative powers of two in the moment comparison. -/
theorem cosh_sum (ok : check xs b σ k = true) (t : ℝ) :
    (∑ i : Fin xs.length, (xs.get i:ℝ) * Real.cosh (t*i.val)) ≤
      xs.sum * Real.exp (((σ:ℝ)*2^b)^2*t^2 / 2) := by
  rw [Real.exp_eq_exp_ℝ]
  let a (i : Fin xs.length) := (xs.get i:ℝ) * Real.cosh (t*i.val)
  let f (i : Fin xs.length) (n : ℕ) := (xs.get i:ℝ) *
    ((t*(i.val:ℝ))^(2*n) / (2*n).factorial)
  have hi (i : Fin xs.length) : HasSum (f i) (a i) :=
    (Real.hasSum_cosh (t*i.val)).mul_left (xs.get i:ℝ)
  have hc := hasSum_sum (s := Finset.univ) (L := SummationFilter.unconditional ℕ)
    (f := f) (a := a) (fun i _ => hi i)
  refine hasSum_le ?_ hc ((NormedSpace.expSeries_div_hasSum_exp
    (((σ:ℝ)*2^b)^2*t^2 / 2)).mul_left (xs.sum:ℝ))
  intro n
  have h : 0 < (factor n:ℝ) := by
    have h := Nat.factorial_pos (2*n)
    rw [factorial_eq] at h
    exact_mod_cast Nat.pos_of_mul_pos_right h
  have he : (∑ i : Fin xs.length, (xs.get i:ℝ) *
      ((t*(i.val:ℝ))^(2*n) / (2*n).factorial)) =
        (moment xs n:ℝ) * (t^(2*n) / (2*n).factorial) := by
    rw [moment_sum, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [mul_pow]
    ring
  dsimp only [f]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (moment_bound ok n) ?_) ?_
  · rw [pow_mul]
    positivity
  rw [factorial_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,mul_pow _ (t^2) n,← pow_mul _ 2 n,← pow_mul t 2 n]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  apply le_of_eq
  field_simp

def atom (b : ℕ) (xs : List ℕ) (i : Fin xs.length) : Measure ℝ :=
  let x := (i.val:ℝ) / 2^b
  (xs.get i:ℝ≥0∞) • (Measure.dirac x + Measure.dirac (-x))

def law (b : ℕ) (xs : List ℕ) : Measure ℝ :=
  (2 * (xs.sum:ℝ≥0∞))⁻¹ • ∑ i, atom b xs i

theorem positive_mass (h : 0 < xs.sum) : 2 * (xs.sum:ℝ≥0∞) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast h.ne')

theorem law_prob (b : ℕ) (h : 0 < xs.sum) : IsProbabilityMeasure (law b xs) := by
  constructor
  have he : ∑ i : Fin xs.length, atom b xs i Set.univ = 2 * (xs.sum:ℝ≥0∞) := by
    have hw : ∑ i : Fin xs.length, (xs.get i:ℝ≥0∞) = xs.sum := by exact_mod_cast sum_weights xs
    simp only [atom, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ← Finset.sum_mul, hw, mul_comm]
  rw [law,Measure.smul_apply, Measure.finsetSum_apply, he,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (positive_mass h) (by finiteness)

theorem sign_integrable (f : ℝ → ℝ) (x : ℝ) :
    Integrable f (Measure.dirac x + Measure.dirac (-x)) :=
  integrable_add_measure.mpr ⟨integrable_dirac (by finiteness),integrable_dirac (by finiteness)⟩

theorem atom_integrable (f : ℝ → ℝ) (b : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    Integrable f (atom b xs i) :=
  (sign_integrable _ _).smul_measure (ENNReal.natCast_ne_top _)

theorem law_integrable (f : ℝ → ℝ) (b : ℕ) (h : 0 < xs.sum) : Integrable f (law b xs) :=
  (integrable_finsetSum_measure.mpr (fun i _ => atom_integrable f b xs i)).smul_measure
    (ENNReal.inv_ne_top.mpr (positive_mass h))

theorem on_grid (i b : ℕ) : quantize b ((i:ℝ)/2^b) = (i:ℝ)/2^b := by
  have h : 0 ≤ (i:ℝ) / 2^b := by positivity
  simp only [quantize, ite_eq_right (not_lt.mpr h), abs_of_nonneg h,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0), Nat.floor_natCast]

theorem atom_mgf (t : ℝ) (b : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    mgf (quantize b) (atom b xs i) t =
      2 * ((xs.get i:ℝ) * Real.cosh (t/2^b*i.val)) := by
  simp only [mgf, atom, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_dirac, integral_dirac, quantize_neg, on_grid, Real.cosh_eq,
    mul_neg, ← mul_div_assoc, div_mul_eq_mul_div]
  ring

theorem law_mgf (t : ℝ) (b : ℕ) (xs : List ℕ) :
    mgf (quantize b) (law b xs) t = (xs.sum:ℝ)⁻¹ *
      ∑ i : Fin xs.length, (xs.get i:ℝ) * Real.cosh (t/2^b*i.val) := by
  rw [mgf, law, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun i _ => atom_integrable _ b xs i)]
  change _ * ∑ i, mgf (quantize b) (atom b xs i) t = _
  simp only [atom_mgf, ← Finset.mul_sum]
  norm_num
  ring

theorem estimate (ok : check xs b σ k = true) :
    HasSubgaussianMGF (quantize b) (sqProxy σ) (law b xs) where
  integrable_exp_mul _ := law_integrable _ _ (checked_nonempty ok)
  mgf_le t := by
    have hs : 0 < (xs.sum:ℝ) := by exact_mod_cast checked_nonempty ok
    rw [law_mgf, inv_mul_le_iff₀ hs, coe_sqProxy]
    have he : ((σ:ℝ)*2^b)^2 * (t/2^b)^2 / 2 = (σ:ℝ)^2 * t^2 / 2 := by
      rw [← mul_pow, mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0), mul_pow]
    simpa only [he] using cosh_sum ok (t/2^b)

/-- Using the verified mass function needs no normal sampling hypothesis. -/
def checked (xs : List ℕ) (ok : check xs b σ k = true) : ErrorLaw b (σ:ℝ) where
  measure := law b xs
  prob := law_prob b (checked_nonempty ok)
  estimate := estimate ok

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Mass
