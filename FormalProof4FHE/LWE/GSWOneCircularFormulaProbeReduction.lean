import FormalProof4FHE.LWE.GSWOneCircularFormulaTestSemantics

/-! # Reducing local Walsh bounds through a formula cut -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaProbe
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave
open MaskFormula
open FormulaTest

section

variable {q n m w : ℕ} [NeZero q] {α : Type}
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)
local notation "Tr" => Shape n m w
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## Cost of conditioning on the cut output -/

theorem mass_sum {ι : Type} [Fintype ι] (z : Shift) (T : Rows) (j : Pos) (t : ℕ)
    (F : Fn) (G : ι → Fn) (he : ∀ X, F X = ∑ a, G a X) :
    mass z T j t F ≤ ∑ a, mass z T j t (G a) := by
  unfold mass
  simp only [← WaveEnergy.expect_sum]
  refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
  have hh (X : Raw) : corr T j t s F X = ∑ a, corr T j t s (G a) X := by
    simp only [corr,he,mul_sum,Finset.expect_eq_sum_div_card]
    rw [sum_comm,sum_div]
  rw [hh]
  exact abs_sum_le_sum_abs _ _

theorem split [Fintype α] {A B C : Tr} (hc : Cut A B C) (z : Shift) (T : Rows)
    (j : Pos) (t : Fin w) {F : Fn} (hf : Tests α A F) (W : Fn) {b : ℝ}
    (h : ∀ G H, Tests α B G → Tests α C H → mass z T j t (W*(G*H)) ≤ b) :
    mass z T j t (W*F) ≤ (Fintype.card α:ℝ)*b := by
  obtain ⟨G,H,hg,hh,he⟩ := factors hc hf
  refine (mass_sum z T j t _ (fun a ↦ W*(G a*H a)) (by
    intro X
    simp only [Pi.mul_apply,he,mul_sum])).trans ?_
  exact (sum_le_card_nsmul univ _ b (fun a _ ↦ h _ _ (hg a) (hh a))).trans_eq (by
    rw [card_univ,nsmul_eq_mul])

theorem remote (hq : q = 2^w) {A : Tr} (z : Shift) {j : Pos} {t : Fin w}
    {T : Rows} (h : Limited A j t T 0) {F : Fn} (hf : Tests α A F) (W : Fn) :
    mass z T j t (W*F) ≤ mass z T j t W := by
  refine expect_le_expect fun s _ ↦ expect_le_expect fun A _ ↦ ?_
  have hh (X : Raw) : corr T j t s (W*F) X = corr T j t s W X * F X := by
    rw [corr,corr,expect_mul]
    refine expect_congr rfl fun U hu ↦ ?_
    rw [Pi.mul_apply,hf.fixed hq h X U hu,mul_assoc]
  rw [hh,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf.bounded _)

/-! ## Reductions that compose in the presence of other factors -/

/-- A reduction must work after any further restriction of the selected rows.
The multiplier W can include all factors from the other side of a cut. -/
def Reduces (α : Type) [Fintype α] (z : Shift) (j : Pos) (t : Fin w)
    (T : Rows) (A B : Tr) (e : ℕ) : Prop :=
  ∀ D ⊆ T, ∀ F, Tests α A F → ∀ W : Fn, ∀ b : ℝ, 0 ≤ b →
    (∀ G, Tests α B G → mass z D j t (W*G) ≤ b) →
      mass z D j t (W*F) ≤ (Fintype.card α:ℝ)^e*b

theorem refl [Fintype α] (z : Shift) (j : Pos) (t : Fin w) (T : Rows) (A : Tr) :
    Reduces α z j t T A A 0 := by
  intro D _ F hf W b _ h
  simpa using h F hf

theorem drop [Fintype α] [Nonempty α] (hq : q = 2^w) (z : Shift) {j : Pos} {t : Fin w}
    {T : Rows} {A : Tr} (h : Limited A j t T 0) :
    Reduces α z j t T A .free 0 := by
  intro D hd F hf W b _ hb
  obtain ⟨a⟩ := ‹Nonempty α›
  have h1 : Tests α (.free : Tr) (1 : Fn) :=
    ⟨_,.free (fun _ ↦ a),fun _ _ ↦ true,rfl⟩
  have hh := hb 1 h1
  rw [mul_one] at hh
  rw [pow_zero,one_mul]
  exact (remote hq z (h.sub hd) hf W).trans hh

theorem Reduces.sub [Fintype α] {z : Shift} {j : Pos} {t : Fin w} {T D : Rows}
    {A B : Tr} {e : ℕ} (h : Reduces α z j t T A B e) (hd : D ⊆ T) :
    Reduces α z j t D A B e :=
  fun _ hs ↦ h _ (hs.trans hd)

theorem Reduces.join [Fintype α] [Nontrivial α] {z : Shift} {j : Pos} {t : Fin w}
    {T : Rows} {A B C P S : Tr} {a b : ℕ} (h : Reduces α z j t T B P a)
    (g : Reduces α z j t T C S b) (hc : Cut A B C) :
    Reduces α z j t T A (.pair P S) (1+a+b) := by
  intro D hd F hf W c hc' hh
  rw [pow_add,pow_add,pow_one,mul_assoc,mul_assoc]
  refine split hc z D j t hf W ?_
  intro G H hG hH
  rw [mul_comm G H,← mul_assoc]
  refine h D hd _ hG _ _ (by positivity) ?_
  intro R hR
  rw [mul_right_comm W H R]
  refine g D hd _ hH _ _ hc' ?_
  intro U hU
  rw [mul_assoc]
  exact hh _ (hR.product hU)

theorem Reduces.apply [Fintype α] {z : Shift} {j : Pos} {t : Fin w}
    {T : Rows} {A B : Tr} {e : ℕ} (h : Reduces α z j t T A B e) {F : Fn}
    (hf : Tests α A F) {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ G, Tests α B G → mass z T j t G ≤ b) :
    mass z T j t F ≤ (Fintype.card α:ℝ)^e*b := by
  simpa only [one_mul] using h T (Subset.refl _) F hf 1 b hb (fun G hh ↦ by
    rw [one_mul]
    exact hg G hh)

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaProbe
