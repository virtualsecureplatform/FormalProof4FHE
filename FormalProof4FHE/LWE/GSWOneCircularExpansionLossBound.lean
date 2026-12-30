import FormalProof4FHE.LWE.GSWOneCircularWireFormulaReduction

/-! # An explicit gate allowance for the existing GSW dimensions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExpansionLoss
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaTest FormulaEstimate
open FormulaDecay (charged)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "M" => count k
local notation "Tr" => Shape (dimension k) (count k) (width k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))

/-! ## An exponential multiplier under iterated square roots -/

theorem pay_diagonal (d b : ℕ → ℕ) (h : ∀ᶠ i in atTop, b i + i ≤ d i) :
    negligible (fun i ↦ ENNReal.ofReal ((2:ℝ)^b i * (1/2)^d i)) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h] with i hi
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2:ℝ)^b i * (1/2)^(b i+i) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
        (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num

theorem pay_root (b : ℕ → ℕ) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (h : negligible fun i ↦ ENNReal.ofReal ((2:ℝ)^(2*b i)*f i)) :
    negligible fun i ↦ ENNReal.ofReal ((2:ℝ)^b i*Real.sqrt (f i)) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ by positivity) ?_
  simp only [mul_pow,← pow_mul,fun i ↦ Real.sq_sqrt (hp i)]
  simpa only [mul_comm 2] using h

theorem pay_factor (a : ℕ) (b : ℕ → ℕ) (f : ℕ → ℝ)
    (h : negligible fun i ↦ ENNReal.ofReal ((2:ℝ)^b i*f i)) :
    negligible fun i ↦ ENNReal.ofReal
      ((2:ℝ)^b i * (4*count i*width i*((i+1:ℕ):ℝ)^a*f i)) := by
  simp only [mul_left_comm ((2:ℝ)^_)]
  exact charged a _ h

/-- One factor of two in the exponent per square root, including the base case. -/
theorem scaled (d b : ℕ → ℕ) (r u c : ℕ)
    (h : ∀ᶠ i in atTop, 2^(u+1)*b i+i ≤ d i) :
    negligible fun i ↦ ENNReal.ofReal ((2:ℝ)^b i *
      rate (count i) (width i) (d i) r (i+1) u c) := by
  induction u generalizing b c with
  | zero =>
    simp only [rate]
    have hh := pay_root b (fun i ↦ (1/2:ℝ)^d i) (fun _ ↦ by positivity)
      (pay_diagonal d (fun i ↦ 2*b i) (by simpa only [zero_add,pow_one] using h))
    simpa only [pow_zero,mul_one] using pay_factor 0 b _ hh
  | succ u ih =>
    have hh : ∀ᶠ i in atTop, 2^(u+1)*(2*b i)+i ≤ d i := by
      simpa only [pow_succ _ (u+1),mul_assoc] using h
    have hd := pay_diagonal d (fun i ↦ 2*b i) (by
      filter_upwards [hh] with i hi
      exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _) hi)
    have hr := ih (fun i ↦ 2*b i) (c*c) hh
    simp only [rate]
    refine pay_factor _ b _ (pay_root _ _ (fun _ ↦ add_nonneg
      (nonneg _ _ _ _ _ _ _) (by positivity)) ?_)
    simp only [mul_add]
    exact negligible_ofReal_add hr hd

/-! ## Surplus gates paid for by the native dimension -/

def probes := (k+1)^4

def rounds := 2*stride 1*20

noncomputable def error := rate M W (probes k) 1 (k+1) rounds 2

theorem error_nonneg : 0 ≤ error k := nonneg _ _ _ _ _ _ _

theorem reads_one (hk : FormulaDecay.Ready k 1) (hk' : 33 ≤ k+1)
    (z : Shift) (A : Tr) (ha : Reads 1 A) (F : Fn) (hf : Tests Bool A F) :
    deviation z F ≤ error k := by
  have hn : (k+1)*probes k ≤ N := by
    rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula,probes,← pow_succ',show 4+1 = 5 from rfl]
    omega
  have hd : probes k + 1 ≤ N := by
    rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula,probes]
    have hp : 1 ≤ (k+1)^4 := Nat.one_le_pow _ _ (by omega)
    have hu : (k+1)^4 ≤ (k+1)^5 := Nat.pow_le_pow_right (Nat.succ_pos k) (show 4 ≤ 5 by decide)
    omega
  have hs := sparse ha hn
  have hw := (FormulaDecay.eligible_of_reads k ha (by simpa using hk')).2
  have hx := FormulaEstimate.polynomial (α := Bool) (w := W) (q := modulus k)
    (x := k+1) (d := probes k) (r := 1) (e := 20) (A := A) (F := F)
    (by unfold modulus; rfl) z hs (le_refl _) hk.2 hd le_rfl hw hf
  rw [Fintype.card_bool] at hx
  exact hx

def Allowed (b : ℕ → ℕ) : Prop :=
  ∀ᶠ i in atTop, 2^(rounds+1)*b i+i ≤ probes i

theorem negligible_error (b : ℕ → ℕ) (h : Allowed b) :
    negligible (fun i ↦ ENNReal.ofReal ((2:ℝ)^b i * error i)) :=
  scaled probes b 1 rounds 2 h

/-- Any fixed multiple of the cube fits the allowance eventually. -/
theorem cubic (a : ℕ) : Allowed (fun i ↦ a*(i+1)^3) := by
  filter_upwards [eventually_ge_atTop (2^(rounds+1)*a)] with i hi
  have hh : i ≤ (i+1)^3 :=
    (Nat.le_succ i).trans (le_self_pow₀ (Nat.succ_pos _) (by decide : (3:ℕ) ≠ 0))
  rw [probes,pow_succ' _ 3,← mul_assoc,add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hi) hh

end

end FormalProof4FHE.LWE.GSWOneCircular.ExpansionLoss
