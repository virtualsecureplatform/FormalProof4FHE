import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingHash

/-! # Native sample count, extraction loss and enlarged error budget -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

noncomputable def samplesPoly : Polynomial ℕ :=
  (size+1)*(Polynomial.X+1)^2 + 2*Polynomial.X + 1

theorem samples_eval : samplesPoly.eval k = r₀ := by
  simp only [samplesPoly,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  rfl

theorem price_bound (m : ℕ) :
    price k m ≤ (needed k m:ℝ) * (1/2:ℝ)^k := by
  have hh : Fintype.card vec * 2^(2*k) ≤ 2^r₀ := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos (modulus k))
      (Nat.le_succ N))).trans (masking_cardinality_margin k)
  have hu : (Fintype.card vec:ℝ) * (2:ℝ)^(2*k) ≤ 2^r₀ := by exact_mod_cast hh
  unfold price Recycle.cost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm k 2,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu

noncomputable def totalCost (P : Polynomial ℕ) := poolSize P * rowPolynomial + rowPolynomial

theorem total_eval (P : Polynomial ℕ) :
    (totalCost P).eval k = needed k ((poolSize P).eval k) := by
  simp only [totalCost,Polynomial.eval_add,Polynomial.eval_mul,rowPolynomial_eval]
  rfl

def allowance (Q : Polynomial ℕ) (i : ℕ) := (Q.eval i + 1) * GSWOneCircular.weight i

noncomputable def slack (Q : Polynomial ℕ) := (samplesPoly+1)*(Q+1)

theorem room (Q : Polynomial ℕ) :
    r₀ * allowance Q k + allowance Q k ≤ tolerance (slack Q) k := by
  rw [← Nat.succ_mul,allowance,← mul_assoc,tolerance,slack,
    Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_add,samples_eval,Polynomial.eval_one]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_left _ _)

theorem wide_room (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, publicSamples i * allowance Q i ≤ wideRadius i := by
  filter_upwards [eventually_polynomial_lt (samplesPoly*(Q+1))] with i hi
  rw [Polynomial.eval_mul,samples_eval,Polynomial.eval_add,Polynomial.eval_one] at hi
  rw [allowance,← mul_assoc,mul_comm,wideRadius]
  exact Nat.mul_le_mul_left _ (hi.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
