import FormalProof4FHE.LWE.GSWOneCircularNativeLogGapPatterns

/-! # A logarithmic interval above each gadget bit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLogGap
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (response expose)
open NativeRedact (change coarse high height step cost upper)
open NativeFixedBody (Covers volume)
open GSWQuadraticPreimageGSW

/-! ## A product bound on the average list length -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "delta" s:arg => shift k T (turn ι s)

def choices (g : ℕ) (c : Fin M) (x : R) :=
  options (step k c) (2^g) ((2:R)^height k c) x

theorem shift_values (s : Ks) (c : Fin M) :
    (delta s) c = 0 ∨ (delta s) c = (2:R)^height k c ∨ (delta s) c = -((2:R)^height k c) := by
  unfold shift height
  cases NativeHints.address k c with
  | none => exact .inl rfl
  | some a =>
    dsimp only
    split
    · rcases NativeCarry.turn_values («R» := R) ι s a.1 a.2.1 with h|h|h
      · left; simp [h]
      · right; right; simp [h,pow_succ]
      · right; left; simp [h,pow_succ]
    exact .inl rfl

theorem subset (g : ℕ) (b : Body) :
    possibilities k ι T g b ⊆ Fintype.piFinset (fun c ↦ choices k g c (b c)) := by
  intro x hx
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
  refine Fintype.mem_piFinset.mpr fun c ↦ ?_
  rcases shift_values k ι T s c with h|h|h <;> simp [high,NativeRedact.upper,h,choices,options]

theorem volume_le (g : ℕ) : volume k (catalog k ι T g) ≤ (1+2*(1/2:ℝ)^g)^M := by
  let f := fun c x ↦ ((choices k g c x).card:ℝ)
  calc
    _ ≤ 𝔼 b : Body, ∏ c, f c (b c) := by
      refine Finset.expect_le_expect fun b _ ↦ ?_
      have hl := (Finset.card_image_le (f := choose k ι T g b)).trans
        (Finset.card_le_card (subset k ι T g b))
      rw [Fintype.card_piFinset] at hl
      simpa only [catalog,Nat.cast_prod,f] using Nat.cast_le (α := ℝ) |>.mpr hl
    _ = ∏ c, 𝔼 x, f c x := product_mean f
    _ ≤ _ := by
      rw [show (1+2*(1/2:ℝ)^g)^M = ∏ _ : Fin M, (1+2*(1/2:ℝ)^g) by simp]
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.expect_nonneg fun _ _ ↦ Nat.cast_nonneg _
      intro c _
      have hj : height k c ≤ width k := by
        unfold height
        cases NativeHints.address k c with
        | none => exact Nat.zero_le _
        | some a => exact a.2.2.isLt
      exact mean_options (show modulus k = 2^width k by unfold modulus; rfl) hj g

end

/-! ## Logarithmic omission suffices for the full set of columns -/

section

variable (k : ℕ)
local notation "M" => count k
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

theorem volume_exp {g : ℕ} (hg : M ≤ 2^g) :
    volume k (catalog k ι T g) ≤ Real.exp 2 := by
  refine (volume_le k ι T g).trans ?_
  have ht : 1+2*(1/2:ℝ)^g ≤ Real.exp (2*(1/2:ℝ)^g) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) ht M).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,div_pow,one_pow,← mul_div_assoc,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [show (M:ℝ) ≤ (2:ℝ)^g by exact_mod_cast hg]

def omitted : ℕ := Nat.log 2 M + 1

theorem enough : M ≤ 2^omitted k :=
  (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le

theorem secure (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop,
      ∃ (e : Place i) (U : Finset (Fin (dimension i))) (g : ℕ),
        (∀ p, e p ∈ U) ∧ NativeRedact.Reads i U g (f i) ∧ count i ≤ 2^g) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2)
  apply NativeFixedBody.family hl P (Polynomial.C c) f hf
  filter_upwards [h] with i hi
  obtain ⟨e,U,g,hU,hr,hg⟩ := hi
  rw [Polynomial.eval_C]
  exact ⟨e,U,catalog i e U g,hU,covers i e U _ hr,(volume_exp i e U hg).trans hc⟩

theorem family (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, NativeRedact.Reads i Finset.univ (omitted i) (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [h] with i hi
  exact ⟨NativeCarry.place i,Finset.univ,omitted i,fun _ ↦ Finset.mem_univ _,hi,enough i⟩

theorem length_le : omitted k ≤ 12 * logWidth k + 4 := by
  change Nat.log 2 M + 1 ≤ _
  apply Nat.log_lt_of_lt_pow
  · rw [show M = rowPolynomial.eval k from (rowPolynomial_eval k).symm]
    simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
      Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_pow]
    positivity
  have hk : k+1 < 2^logWidth k := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  rw [pow_add,mul_comm 12, pow_mul]
  have h : M ≤ 16*(k+1)^12 := by
    have hc : M = rowPolynomial.eval k := (rowPolynomial_eval k).symm
    rw [hc]
    simp only [rowPolynomial,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
      Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_pow]
    ring_nf
    gcongr <;> norm_num
  apply h.trans_lt
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hk (by decide : 12 ≠ 0)) (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLogGap
