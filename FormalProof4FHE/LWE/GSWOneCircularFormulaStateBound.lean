import FormalProof4FHE.LWE.GSWOneCircularExpansionLossBound

/-! # Paying for a growing state space in the formula estimate -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaState
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave
open MaskFormula
open FormulaTest
open FormulaProbe
open FormulaShrink
open FormulaEstimate (rate nonneg Sparse stride shrink_cost)

section

variable {q n m w : ℕ} [NeZero q] {α : Type}
local notation "Tr" => Shape n m w
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## The state cost through a second moment estimate -/

/-- The two evaluations in the smaller test carry paired states. Taking
a square root then restores the original state cost. -/
theorem root {a e u : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) :
    Real.sqrt (a^2*e+u) ≤ a*Real.sqrt (e+u) := by
  have hp : 0 ≤ a := by linarith
  have ht : 1 ≤ a^2 := one_le_pow₀ ha
  have hs : u ≤ a^2*u := le_mul_of_one_le_left hu ht
  calc
    _ ≤ Real.sqrt (a^2*(e+u)) := Real.sqrt_le_sqrt (by rw [mul_add]; gcongr)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]

theorem lift {c b p r u : ℕ} (hc : c ≤ 2^b)
    {e v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    t * ((c:ℝ)^(p*r)*Real.sqrt ((2:ℝ)^((2*b)*(p*r)*u)*e+v)) ≤
      (2:ℝ)^(b*(p*r)*(u+1)) * (t*Real.sqrt (e+v)) := by
  have h : (c:ℝ)^(p*r) ≤ (2:ℝ)^(b*(p*r)) := by
    rw [pow_mul 2 b (p*r)]
    exact_mod_cast Nat.pow_le_pow_left hc (p*r)
  have ha : (1:ℝ) ≤ 2^(b*(p*r)*u) := one_le_pow₀ (by norm_num)
  rw [show 2*b*(p*r)*u = b*(p*r)*u*2 from by ring,pow_mul _ _ 2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h (root ha hv) (Real.sqrt_nonneg _)
    (by positivity)) ht).trans_eq ?_
  rw [mul_add _ u 1,mul_one,pow_add]
  ring

theorem paired {b : ℕ} [Fintype α] (hc : Fintype.card α ≤ 2^b) :
    Fintype.card (α × α) ≤ 2^(2*b) := by
  rw [Fintype.card_prod,two_mul,pow_add]
  exact Nat.mul_le_mul hc hc

/-! ## Arbitrary alphabets charged by their bit length -/

theorem estimate [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift) (x : ℕ)
    {A : Tr} {h r d s u b : ℕ} (ha : Sparse r s A) (hr : r ≤ 2^h)
    (hn : d+r ≤ n) (hd : (r+1)^(4*h*r)*d ≤ s) (hs : MaskFormula.weight A ≤ r*(2^h)^u)
    (hc : Fintype.card α ≤ 2^b) {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ 2^(b*(4*h*r)*u)*rate m w d r x u 0 := by
  induction u generalizing α A F b with
  | zero =>
    rw [rate,mul_zero,pow_zero,one_mul]
    simp only [pow_zero,mul_one] at hs
    exact FormulaEstimate.base hq z (by omega) hf
  | succ u ih =>
    let ε : ℝ := 2^(2*b*(4*h*r)*u)*rate m w d r x u 0
    have he (P : Tr) (hp : MaskFormula.weight P ≤ r*(2^h)^u) (hu : Sparse r s P)
        (H : Fn) (hH : Tests (α × α) P H) : deviation z H ≤ ε :=
      ih hu hp (paired hc) hH
    refine (FormulaEstimate.round hq z ha (by positivity) (shrink_cost hr hs) hd he hf).trans ?_
    rw [rate,mul_zero,mul_zero,pow_zero,mul_one]
    exact lift hc (by positivity) (by positivity)

theorem polynomial [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift)
    {A : Tr} {r d s e x b : ℕ} (ha : Sparse r s A) (hr : 1 ≤ r) (hx : (2^stride r)^r ≤ x)
    (hn : d+r ≤ n) (hd : x*d ≤ s) (hs : MaskFormula.weight A ≤ x^e)
    (hc : Fintype.card α ≤ 2^b) {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ 2^(b*(4*Nat.log 2 x*r)*(2*stride r*e))*rate m w d r x (2*stride r*e) 0 := by
  obtain ⟨h,hl,hu,hc',hw⟩ := FormulaEstimate.choose hr hx
  have hh : h ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hu
  have hb : MaskFormula.weight A ≤ r*(2^h)^(2*stride r*e) := by
    rw [pow_mul (2^h)]
    exact (hs.trans (Nat.pow_le_pow_left hw _)).trans (Nat.le_mul_of_pos_left _ hr)
  refine (estimate hq z x ha hl hn ((Nat.mul_le_mul_right _ hc').trans hd) hb hc hf).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (nonneg _ _ _ _ _ _ _)
  gcongr

/-! ## Cubically many state bits and logarithmically many cuts -/

theorem square_le_pow {h : ℕ} (hh : 4 ≤ h) : h^2 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2]
    nlinarith

theorem log_budget (C : ℕ) :
    ∀ᶠ i in atTop, C * Nat.log 2 (i+1) ≤ i := by
  filter_upwards [eventually_ge_atTop (2^(C+4))] with i hi
  let h := Nat.log 2 (i+1)
  have hh : C+4 ≤ h := Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.le_succ _))
  have hu : h^2 ≤ i+1 := (square_le_pow (by omega : 4 ≤ h)).trans
    (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  change C*h ≤ i
  nlinarith

def charge (r u C i : ℕ) := C*(i+1)^3*(4*Nat.log 2 (i+1)*r)*u

theorem fits (r u C : ℕ) :
    ∀ᶠ i in atTop, 2^(u+1)*charge r u C i+i ≤ ExpansionLoss.probes i := by
  let c := 2^(u+1)*C*4*r*u
  filter_upwards [log_budget c] with i hi
  have hh : i ≤ (i+1)^3 :=
    (Nat.le_succ i).trans (le_self_pow₀ (Nat.succ_pos _) (by decide : (3:ℕ) ≠ 0))
  calc
    _ = c*Nat.log 2 (i+1)*(i+1)^3 + i := by unfold charge c; ring
    _ ≤ i*(i+1)^3+(i+1)^3 := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hh
    _ = _ := by unfold ExpansionLoss.probes; ring

theorem negligible_scaled (r u C : ℕ) :
    negligible fun i ↦ ENNReal.ofReal ((2:ℝ)^charge r u C i *
      rate (Security.count i) (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.width i)
        (ExpansionLoss.probes i) r (i+1) u 0) :=
  ExpansionLoss.scaled ExpansionLoss.probes _ r u 0 (fits r u C)

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaState
