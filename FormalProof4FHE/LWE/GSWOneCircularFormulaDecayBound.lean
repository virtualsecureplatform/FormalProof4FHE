import FormalProof4FHE.LWE.GSWOneCircularFormulaEstimateBound
import FormalProof4FHE.LWE.GSWOneCircularLinearPublicSecurity

/-! # Negligible error on the existing GSW dimension and width -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaDecay
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Finset
open MaskWave WaveEnergy MaskFormula FormulaTest FormulaEstimate

section

variable (k : ℕ)
local notation "W" => width k
local notation "M" => count k
local notation "N" => dimension k
local notation "Tr" => Shape (dimension k) (count k) (width k)
local notation "Fn" => HelperEntropy.Observation k → ℝ
local notation "Shift" => Bits (dimension k) → (Fin (count k) → ZMod (modulus k))

/-! ## Polynomial cost and negligible errors -/

noncomputable def scaleBy (a : ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * rowPolynomial * (Polynomial.X + 1)^2 * (Polynomial.X + 1)^a

theorem scaleBy_eval (a : ℕ) :
    (((scaleBy a).eval k : ℕ):ℝ) = 4*M*W*((k+1:ℕ):ℝ)^a := by
  simp only [scaleBy,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval]
  change (((4*M*(k+1)^2*(k+1)^a:ℕ):ℝ)) = 4*M*((((k+1)^2:ℕ)):ℝ)*((k+1:ℕ):ℝ)^a
  push_cast
  rfl

theorem charged (a : ℕ) (f : ℕ → ℝ) (hf : negligible fun i ↦ ENNReal.ofReal (f i)) :
    negligible fun i ↦ ENNReal.ofReal
      (4*count i*width i*((i+1:ℕ):ℝ)^a*f i) := by
  have he (i : ℕ) : ENNReal.ofReal (4*count i*width i*((i+1:ℕ):ℝ)^a*f i) =
      (((scaleBy a).eval i : ℕ):ℝ≥0∞)*ENNReal.ofReal (f i) := by
    rw [← scaleBy_eval,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  simp only [he]
  exact negligible_polynomial_mul hf _

theorem rooted (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (hf : negligible fun i ↦ ENNReal.ofReal (f i)) :
    negligible fun i ↦ ENNReal.ofReal (Real.sqrt (f i)) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
  simpa only [fun i ↦ Real.sq_sqrt (hp i)] using hf

theorem decay (r u c : ℕ) :
    negligible fun i ↦ ENNReal.ofReal (rate (count i) (width i) i r (i+1) u c) := by
  induction u generalizing c with
  | zero =>
    simpa only [rate,pow_zero,mul_one] using charged 0 _
      (rooted _ (fun _ ↦ by positivity) DiscreteGaussianTail.half_pow_negligible)
  | succ u ih =>
    simp only [rate]
    refine charged _ _ (rooted _ ?_ (negligible_ofReal_add (ih (c*c))
      DiscreteGaussianTail.half_pow_negligible))
    intro i
    exact add_nonneg (nonneg _ _ _ _ _ _ _) (by positivity)

/-! ## Specialization to the rows and levels of the existing GSW family -/

/-- Eligibility does not require a uniform read bound on every mask bit.
At each plane, k(k+1) selected rows suffice. -/
def Eligible (r e : ℕ) (A : Tr) : Prop :=
  Sparse r ((k+1)*k) A ∧ MaskFormula.weight A ≤ (k+1)^e

def Test (α : Type) (r e : ℕ) (F : Fn) : Prop :=
  ∃ A : Tr, Eligible k r e A ∧ Tests α A F

noncomputable def loss (r e c : ℕ) :=
  FormulaEstimate.rate M W k r (k+1) (2*stride r*e) c

theorem loss_nonneg (r e c : ℕ) : 0 ≤ loss k r e c := nonneg _ _ _ _ _ _ _

theorem negligible_loss (r e c : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (loss i r e c)) := decay _ _ _

def Ready (r : ℕ) : Prop := r ≤ k ∧ (2^stride r)^r ≤ k+1

theorem eventually_ready (r : ℕ) : ∀ᶠ i in atTop, Ready i r := by
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop ((2^stride r)^r)]
    with i hi hh using ⟨hi,hh.trans (Nat.le_succ _)⟩

theorem dim : 2*(k+1)^2 ≤ N := by
  rw [StoredParity.Circuit.Correction.Worst.Padding.dim_formula]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

theorem bound {α : Type} [Fintype α] [Nontrivial α] {r e : ℕ} (hr : 1 ≤ r)
    (hk : Ready k r) {F : Fn} (hf : Test k α r e F) (z : Shift) :
    deviation z F ≤ loss k r e (Fintype.card α) := by
  obtain ⟨A,⟨hs,hv⟩,ha⟩ := hf
  have hn : k+r ≤ N := le_trans (b := 2*(k+1)^2) (by have := hk.1; nlinarith) (dim k)
  unfold loss
  exact FormulaEstimate.polynomial (α := α) (q := modulus k) (w := W) (d := k)
    (n := N) (m := M) (r := r) (s := (k+1)*k) (x := k+1) (e := e)
    (A := A) (F := F) (by unfold modulus; rfl) z hs hr hk.2 hn le_rfl hv ha

theorem eligible_of_reads {A : Tr} {r : ℕ} (h : Reads r A) (hk : 33*r ≤ k+1) :
    Eligible k r 20 A := by
  refine ⟨sparse h (by have := dim k; nlinarith),?_⟩
  have hc : N * M * W ≤ ConcreteBudget.keyBits k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine h.bound.trans ((Nat.mul_le_mul_right _ (hc.trans (KeyLinear.upper k))).trans ?_)
  rw [pow_succ (k+1) 19]
  calc
    33*(k+1)^19*r = (k+1)^19*(33*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk

/-- The mask bits may each be read r times, including all the bits
of the public rows. No height bound is needed. -/
theorem reads {α : Type} {A : Tr} {F : Fn} {r : ℕ} (h : Reads r A)
    (hf : Tests α A F) (hk : 33*r ≤ k+1) : Test k α r 20 F :=
  ⟨A,eligible_of_reads k h hk,hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaDecay
