import FormalProof4FHE.LWE.GSWOneCircularFormulaProbeReduction

/-! # Shrinking a formula while retaining many common probe rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FormulaShrink
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Finset
open MaskWave WaveEnergy ResponseWave
open MaskFormula
open FormulaTest
open FormulaProbe

section

variable {q n m w : ℕ} [NeZero q] {α : Type}
local notation "Pos" => Fin m
local notation "Rows" => Finset (Fin n)
local notation "Tr" => Shape n m w
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## Size and row counts at one recursive cut -/

theorem child {x y p b : ℕ} (hx : 3*x ≤ 2*y) (hy : 2^(p+1)*y ≤ 3^(p+1)*b) :
    2^p*x ≤ 3^p*b := by
  have h := Nat.mul_le_mul_left (2^p) hx
  rw [← mul_assoc,← mul_assoc,← pow_succ] at h
  rw [pow_succ 3] at hy
  rw [mul_comm _ 3,mul_assoc] at h hy
  omega

theorem remaining {s d u v a b r e f : ℕ} (h : s ≤ (r+1)*d)
    (hu : d ≤ (a+1)^e * u) (hv : u ≤ (b+1)^f * v) (hab : a+b = r) :
    s ≤ (r+1)^(1+e+f)*v := by
  calc
    s ≤ (r+1)*((a+1)^e*((b+1)^f*v)) :=
      h.trans (Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ hv)))
    _ ≤ (r+1)*((r+1)^e*((r+1)^f*v)) := by gcongr <;> omega
    _ = _ := by rw [pow_add,pow_add,pow_one]; ring

/-- Keep e cuts in total. Every label remains bounded by its original
multiplicity. Only the selected bits have a read limit r. -/
def Shrinks (α : Type) [Fintype α] (z : Shift) (j : Pos) (t : Fin w) (T : Rows)
    (A : Tr) (r b p : ℕ) : Prop :=
  ∃ (D : Rows) (P : Tr) (e : ℕ), D ⊆ T ∧ T.card ≤ (r+1)^e*D.card ∧ e ≤ p*r ∧
    MaskFormula.weight P ≤ r*b ∧ (∀ x, uses x P ≤ uses x A) ∧ Reduces α z j t D A P e

theorem direct [Fintype α] (z : Shift) (j : Pos) (t : Fin w) (T : Rows) (A : Tr)
    {r b : ℕ} (p : ℕ) (h : MaskFormula.weight A ≤ r*b) : Shrinks α z j t T A r b p :=
  ⟨T,A,0,Subset.refl _,by simp,Nat.zero_le _,h,fun _ ↦ le_rfl,FormulaProbe.refl z j t T A⟩

theorem combine [Fintype α] [Nontrivial α] {z : Shift} {j : Pos} {t : Fin w}
    {T D : Rows} {A B C : Tr} {r a c b p : ℕ} (hr : 0 < r)
    (hc : Cut A B C) (hd : D ⊆ T) (hs : T.card ≤ (r+1)*D.card) (he : a+c = r)
    (hl : Shrinks α z j t D B a b p)
    (hh : ∀ U ⊆ D, Shrinks α z j t U C c b p) :
    Shrinks α z j t T A r b (p+1) := by
  obtain ⟨U,P,e,hu,hv,hf,hb,hg,hp⟩ := hl
  obtain ⟨V,S,f,hx,hy,hn,hw,hz,hm⟩ := hh U hu
  refine ⟨V,.pair P S,1+e+f,hx.trans (hu.trans hd),remaining hs hv hy he,?_,?_,?_,
    (hp.sub hx).join hm hc⟩
  · rw [add_mul,one_mul,← he,mul_add]
    omega
  · rw [MaskFormula.weight,← he,add_mul]
    exact Nat.add_le_add hb hw
  intro x
  rw [uses,hc.uses_add]
  exact Nat.add_le_add (hg x) (hz x)

/-! ## Shrinking on a common subset of the probes -/

theorem unused [Fintype α] [Nonempty α] (hq : q = 2^w) (z : Shift) {j : Pos}
    {t : Fin w} {T : Rows} {A : Tr} (h : Limited A j t T 0) (b p : ℕ) :
    Shrinks α z j t T A 0 b p :=
  ⟨T,.free,0,Subset.refl _,by simp,Nat.zero_le _,by simp [MaskFormula.weight],
    fun x ↦ by simp [uses],FormulaProbe.drop hq z h⟩

theorem shrink [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift) {j : Pos}
    {t : Fin w} {T : Rows} {A : Tr} {r b p : ℕ} (h : Limited A j t T r)
    (hb : 0 < b) (hs : 2^p * MaskFormula.weight A ≤ 3^p * b) :
    Shrinks α z j t T A r b p := by
  induction p generalizing A T r with
  | zero =>
    by_cases hr : r = 0
    · subst r
      exact unused hq z h b _
    simp only [pow_zero,one_mul] at hs
    exact direct z j t T A _ (hs.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr)))
  | succ p ih =>
    by_cases hr : r = 0
    · subst r
      exact unused hq z h b _
    have hp := Nat.pos_of_ne_zero hr
    by_cases ha : 2 ≤ MaskFormula.weight A
    · obtain ⟨B,C,hc,hl,hu⟩ := balanced A ha
      obtain ⟨D,a,c,hd,hs',he,hh,hg⟩ := hc.allocate h
      exact combine hp hc hd hs' he (ih hh (child hl hs))
        fun U hU ↦ ih (hg.sub hU) (child hu hs)
    exact direct z j t T A _ (le_trans (by omega : MaskFormula.weight A ≤ 1)
      (Nat.mul_pos hp hb))

/-- One step has only polynomial losses at logarithmic cut depth
and fixed read multiplicity and alphabet size. -/
theorem local_bound [Fintype α] [Nontrivial α] (hq : q = 2^w) (z : Shift) {j : Pos}
    {t : Fin w} {T : Rows} {A : Tr} {r b p d : ℕ} (h : Limited A j t T r)
    (hb : 0 < b) (hs : 2^p * MaskFormula.weight A ≤ 3^p * b)
    (hd : (r+1)^(p*r)*d ≤ T.card) {ε : ℝ}
    (he : ∀ P : Tr, MaskFormula.weight P ≤ r*b → (∀ x, uses x P ≤ uses x A) →
      ∀ H, Tests (α × α) P H → deviation z H ≤ ε) :
    ∃ D, ∀ F, Tests α A F →
      mass z D j t F ≤ (Fintype.card α:ℝ)^(p*r)*Real.sqrt (ε+(1/2:ℝ)^d) := by
  obtain ⟨D,P,e,_,hv,hf,hb',hg,hp⟩ := shrink (α := α) hq z h hb hs
  have hh : d ≤ D.card := by
    have hu : (r+1)^e*d ≤ (r+1)^e*D.card :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hf)) (hd.trans hv)
    exact Nat.le_of_mul_le_mul_left hu (by positivity)
  refine ⟨D,fun F hF ↦ ?_⟩
  have hk : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine (hp.apply hF (Real.sqrt_nonneg _) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hf) (Real.sqrt_nonneg _))
  intro G hG
  exact energy_le hG.bounded hh fun U _ V _ ↦ he P hb' hg _ (hG.paired hq j t U V)

end

end FormalProof4FHE.LWE.GSWOneCircular.FormulaShrink
