import FormalProof4FHE.LWE.GSWOneCircularFormulaShrinkBound

/-! # Full transcript bounds for mask formulas of arbitrary depth -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaEstimate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave
open MaskFormula
open FormulaTest
open FormulaProbe
open FormulaShrink

section

variable {q n m w : ℕ} [NeZero q] {α : Type}
local notation "Rows" => Finset (Fin n)
local notation "Tr" => Shape n m w
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## A comparison round on the full response vector -/

/-- A set of lightly read rows is required separately on each plane.
The sets can differ. Other bits have no individual budget. -/
def Sparse (r s : ℕ) (A : Tr) : Prop :=
  ∀ j t, ∃ T : Rows, s ≤ T.card ∧ Limited A j t T r

theorem Sparse.sub {r s : ℕ} {A B : Tr} (h : Sparse r s A)
    (hb : ∀ x, uses x B ≤ uses x A) : Sparse r s B := by
  intro j t
  obtain ⟨T,ht,hh⟩ := h j t
  exact ⟨T,ht,fun i hi ↦ (hb _).trans (hh i hi)⟩

theorem sparse {r s : ℕ} {A : Tr} (h : Reads r A) (hs : s ≤ n) :
    Sparse r s A :=
  fun _ _ ↦ ⟨univ,by simpa using hs,fun _ _ ↦ h _⟩

theorem base (hq : q = 2^w) (z : Shift) {d : ℕ} {A : Tr}
    (h : d + MaskFormula.weight A ≤ n) {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ 4*m*w*Real.sqrt ((1/2:ℝ)^d) := by
  apply comparison hq
  intro j t ht
  let v : Fin w := ⟨t,ht⟩
  have hl : Limited A j v (untouched A j v) 0 :=
    fun i hi ↦ le_of_eq (mem_filter.mp hi).2
  have hu := available A j v
  refine ⟨_,fun y ↦ insensitive (hf.shift y).bounded ((hf.shift y).fixed hq hl) z ?_⟩
  omega

theorem round [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift)
    {A : Tr} {r b p d s : ℕ} (ha : Sparse r s A) (hb : 0 < b)
    (hs : 2^p * MaskFormula.weight A ≤ 3^p * b) (hd : (r+1)^(p*r)*d ≤ s) {ε : ℝ}
    (he : ∀ P : Tr, MaskFormula.weight P ≤ r*b → Sparse r s P →
      ∀ H, Tests (α × α) P H → deviation z H ≤ ε)
    {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ 4*m*w*((Fintype.card α:ℝ)^(p*r)*Real.sqrt (ε+(1/2:ℝ)^d)) := by
  apply comparison hq
  intro j t ht
  obtain ⟨T,hT,hl⟩ := ha j ⟨t,ht⟩
  obtain ⟨D,hD⟩ := local_bound (α := α) hq z hl hb hs (hd.trans hT)
    (ε := ε) fun P hp hu ↦ he P hp (ha.sub hu)
  exact ⟨D,fun y ↦ hD _ (hf.shift y)⟩

/-! ## Iterating the comparison with a growing alphabet -/

/-- Neither the formula shape nor the offset occurs in the error term. -/
noncomputable def rate (m w d r x : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 4*m*w*Real.sqrt ((1/2:ℝ)^d)
  | u+1, c => 4*m*w*(x:ℝ)^(4*r*c)*Real.sqrt (rate m w d r x u (c*c)+(1/2:ℝ)^d)

theorem nonneg (m w d r x u c : ℕ) : 0 ≤ rate m w d r x u c := by
  cases u <;> rw [rate] <;> positivity

theorem fee {h x : ℕ} (hh : 2^h ≤ x) (r c : ℕ) : c^(4*h*r) ≤ x^(4*r*c) := by
  have hc : c ≤ 2^c := (Nat.lt_two_pow_self).le
  calc
    _ ≤ (2^c)^(4*h*r) := Nat.pow_le_pow_left hc _
    _ = (2^h)^(4*r*c) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left hh _

theorem shrink_cost {r h v u : ℕ} (hr : r ≤ 2^h) (hv : v ≤ r*(2^h)^(u+1)) :
    2^(4*h)*v ≤ 3^(4*h)*(2^h)^u := by
  calc
    _ ≤ 2^(4*h)*(2^h*(2^h)^(u+1)) :=
      Nat.mul_le_mul_left _ (hv.trans (Nat.mul_le_mul_right _ hr))
    _ = ((2^4*2*2)^h)*(2^h)^u := by
      rw [pow_mul 2 4 h,pow_succ (2^h) u,mul_pow (2^4*2) 2 h,mul_pow (2^4) 2 h]
      ring
    _ ≤ (3^4)^h*(2^h)^u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [pow_mul]

theorem estimate [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift)
    {A : Tr} {h r d s u x : ℕ} (ha : Sparse r s A) (hr : r ≤ 2^h)
    (hx : 2^h ≤ x) (hn : d+r ≤ n) (hd : (r+1)^(4*h*r)*d ≤ s)
    (hs : MaskFormula.weight A ≤ r*(2^h)^u) {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ rate m w d r x u (Fintype.card α) := by
  induction u generalizing α A F with
  | zero =>
    rw [rate]
    simp only [pow_zero,mul_one] at hs
    exact base hq z (by omega) hf
  | succ u ih =>
    let ε := rate m w d r x u (Fintype.card α * Fintype.card α)
    have he (P : Tr) (hp : MaskFormula.weight P ≤ r*(2^h)^u) (hu : Sparse r s P)
        (H : Fn) (hH : Tests (α × α) P H) : deviation z H ≤ ε := by
      simpa only [Fintype.card_prod,ε] using ih hu hp hH
    refine (round hq z ha (by positivity) (shrink_cost hr hs) hd he hf).trans ?_
    rw [rate,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Real.sqrt_nonneg _)
    exact_mod_cast fee hx r (Fintype.card α)

/-! ## Choosing a logarithmic cut depth -/

def stride (r : ℕ) := 4*r*(r+1)+1

theorem choose {r x : ℕ} (hr : 1 ≤ r) (hx : (2^stride r)^r ≤ x) :
    ∃ h : ℕ, r ≤ 2^h ∧ 2^h ≤ x ∧ (r+1)^(4*h*r) ≤ x ∧ x ≤ (2^h)^(2*stride r) := by
  let b := stride r
  let h := Nat.log (2^b) x
  have hb : 1 ≤ b := Nat.succ_pos _
  have hp : 1 < 2^b := lt_of_lt_of_le (by decide : 1 < (2:ℕ)^1)
    (Nat.pow_le_pow_right (by decide) hb)
  have hh : r ≤ h := Nat.le_log_of_pow_le hp hx
  have hu : (2^h)^b ≤ x := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_log_le_self _ (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hx))
  refine ⟨h,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hh),?_,?_,?_⟩
  · exact (le_self_pow₀ (by exact Nat.succ_le_of_lt (by positivity)) (by omega : b ≠ 0)).trans hu
  · exact (fee (le_refl (2^h)) r (r+1)).trans
      ((Nat.pow_le_pow_right (by positivity : 0 < 2^h) (Nat.le_succ _)).trans hu)
  change x ≤ (2^h)^(2*b)
  have ht : h+1 ≤ h*2 := by omega
  calc
    _ ≤ (2^b)^(h+1) := (Nat.lt_pow_succ_log_self hp x).le
    _ ≤ (2^b)^(h*2) := Nat.pow_le_pow_right (by positivity) ht
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring

/-- Arbitrary polynomially many reads in total, with r reads per selected
bit on s rows at every column and level. No depth condition. -/
theorem polynomial [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift)
    {A : Tr} {r d s e x : ℕ} (ha : Sparse r s A) (hr : 1 ≤ r) (hx : (2^stride r)^r ≤ x)
    (hn : d+r ≤ n) (hd : x*d ≤ s) (hs : MaskFormula.weight A ≤ x^e)
    {F : Fn} (hf : Tests α A F) :
    deviation z F ≤ rate m w d r x (2*stride r*e) (Fintype.card α) := by
  obtain ⟨h,hl,hu,hc,hw⟩ := choose hr hx
  refine estimate hq z ha hl hu hn ((Nat.mul_le_mul_right _ hc).trans hd) ?_ hf
  rw [pow_mul (2^h)]
  exact (hs.trans (Nat.pow_le_pow_left hw _)).trans (Nat.le_mul_of_pos_left _ hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaEstimate
