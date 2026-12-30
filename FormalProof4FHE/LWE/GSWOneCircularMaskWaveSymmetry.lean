import FormalProof4FHE.LWE.GSWOneCircularMaskPrecisionRows

/-! # Mask translations and Walsh signs for antiperiodic response tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskWave
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Finset
open MaskPrecision (changeRows undo flip_add flip_inv flip_bit)

section

variable {q n m w : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Rows" => Finset (Fin n)
local notation "Q" => ZMod q
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => (Fin m → ZMod q)
local notation "Fn" => BatchTranscript (ZMod q) n m → ℝ
local notation "Shift" => Bits n → (Fin m → ZMod q)

/-! ## Walsh signs of bit plane translations -/

/-- A Walsh character of the secret, indexed by rows toggled in one bit plane. -/
def wave (s : K) (U : Rows) : ℝ := ∏ i ∈ U, if s i then -1 else 1

theorem abs_wave (s : K) (U : Rows) : |wave s U| = 1 := by
  rw [wave,abs_prod]
  exact prod_eq_one fun i _ ↦ by split <;> simp

def toggle (i : Fin n) (s : K) : K := fun l ↦ if l = i then !(s l) else s l

theorem wave_toggle (i : Fin n) (s : K) (U : Rows) :
    wave (toggle i s) U = if i ∈ U then -wave s U else wave s U := by
  have h : ∀ V : Rows, i ∉ V → wave (toggle i s) V = wave s V :=
    fun V hV ↦ prod_congr rfl fun l hl ↦ by
      have hn : l ≠ i := fun he ↦ hV (he ▸ hl)
      simp [toggle,hn]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi,← insert_erase hi]
    have he (a : K) :
        wave a (insert i (U.erase i)) = (if a i then -1 else 1) * wave a (U.erase i) :=
      prod_insert (notMem_erase _ _)
    rw [he,he,h _ (notMem_erase _ _)]
    cases hs : s i <;> simp [toggle,hs]
  rw [ite_eq_right hi,h _ hi]

theorem orthogonal (U V : Rows) :
    (𝔼 s : K, wave s U * wave s V) = if U = V then 1 else 0 := by
  by_cases he : U = V
  · subst V
    have h (s : K) : wave s U * wave s U = 1 := by
      rw [← sq,← sq_abs,abs_wave,one_pow]
    simp [h]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ U ↔ i ∈ V) := by
    by_contra! hh
    exact he (Finset.ext hh)
  have hinv : Function.Involutive (toggle i) := by
    intro s
    funext l
    by_cases hl : l = i <;> simp [toggle,hl]
  have h := Fintype.expect_equiv (hinv.toPerm _)
    (fun s ↦ wave s U * wave s V) (fun s ↦ -(wave s U * wave s V)) (by
      intro s
      change wave s U * wave s V = -(wave (toggle i s) U * wave (toggle i s) V)
      rw [wave_toggle,wave_toggle]
      by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp_all only [ite_true,
        ite_false,neg_mul,mul_neg,neg_neg,not_true_eq_false,iff_self])
  rw [expect_neg_distrib] at h
  linarith

/-! ## Antiperiodic response tests -/

/-- The offset may be an arbitrary function of the whole secret. -/
def emit (z : Shift) (s : K) (A : Mask) : Raw := (A,binaryEmbed s ᵥ* A + z s)

def act (j : Pos) (t : ℕ) (U : Rows) (X : Raw) : Raw := (changeRows j t U X.1,X.2)

def inc (j : Pos) (u : Q) (X : Raw) : Raw := (X.1,X.2 + Pi.single j u)

def Anti (j : Pos) (u : Q) (F : Fn) : Prop := ∀ X, F (inc j u X) = -F X

def delta (j : Pos) (t : ℕ) (s : K) (A : Mask) (i : Fin n) : Body :=
  Pi.single j (binaryEmbed s i * (MaskPrecision.flip t (A i j) - A i j))

omit [NeZero q] in
theorem change (j : Pos) (t : ℕ) (s : K) (A : Mask) (U : Rows) :
    binaryEmbed s ᵥ* changeRows j t U A = binaryEmbed s ᵥ* A + ∑ i ∈ U, delta j t s A i := by
  funext l
  rw [Pi.add_apply,← sub_eq_iff_eq_add',Finset.sum_apply]
  simp only [Matrix.vecMul,dotProduct,← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ U) (fun i _ hi ↦ by
    rw [MaskPrecision.elsewhere _ _ _ _ (by simp [hi]),sub_self])]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hl : l = j
  · subst l
    simp [delta,MaskPrecision.at_row _ _ _ _ i hi,mul_sub]
  simp [delta,Pi.single_eq_of_ne hl,MaskPrecision.elsewhere j t U A (i := i) (l := l)
    (by simp [hl])]

theorem Anti.delta_one (hq : q = 2^w) {t : ℕ} (ht : t < w) {j : Pos} {F : Fn}
    (h : Anti j (2^t) F) (s : K) (A B : Mask) (b : Body) (i : Fin n) :
    F (B,b + delta j t s A i) = (if s i then -1 else 1) * F (B,b) := by
  cases hs : s i
  · simp [delta,binaryEmbed,hs]
  simp only [delta,binaryEmbed,hs,ite_true,one_mul,neg_mul]
  cases hb : (A i j).val.testBit t
  · rw [flip_add hb,add_sub_cancel_left]
    exact h (B,b)
  have he := flip_add (show (MaskPrecision.flip t (A i j)).val.testBit t = false by
    simp [flip_bit hq ht,hb])
  rw [flip_inv hq ht] at he
  have hd : MaskPrecision.flip t (A i j) - A i j = -(2:Q)^t := by
    rw [eq_neg_iff_add_eq_zero,sub_add_eq_add_sub,← he,sub_self]
  rw [hd,Pi.single_neg,← sub_eq_add_neg]
  have hh := h (B,b - Pi.single j (2^t))
  simp only [inc,sub_add_cancel] at hh
  rw [hh,neg_neg]

theorem Anti.changed (hq : q = 2^w) {t : ℕ} (ht : t < w) {j : Pos} {F : Fn}
    (h : Anti j (2^t) F) (z : Shift) (s : K) (A : Mask) (U : Rows) :
    F (emit z s (changeRows j t U A)) = wave s U * F (act j t U (emit z s A)) := by
  have aux (B : Mask) (b : Body) (V : Rows) :
      F (B,b + ∑ i ∈ V, delta j t s A i) = wave s V * F (B,b) := by
    induction V using Finset.induction_on with
    | empty => simp [wave]
    | @insert i V hi ih =>
      rw [sum_insert hi,add_comm (delta _ _ _ _ i),← add_assoc,h.delta_one hq ht,ih,
        wave,wave,prod_insert hi,mul_assoc]
  simp only [emit,act,change,add_right_comm (binaryEmbed s ᵥ* A) _ (z s)]
  exact aux _ _ _

/-! ## Averaging over arbitrary flips -/

/-- The normalized Walsh coefficient on these mask bits, keeping the entire
response vector fixed. -/
noncomputable def corr (T : Rows) (j : Pos) (t : ℕ) (s : K) (F : Fn) (X : Raw) : ℝ :=
  𝔼 U ∈ T.powerset, wave s U * F (act j t U X)

noncomputable def mass (z : Shift) (T : Rows) (j : Pos) (t : ℕ) (F : Fn) : ℝ :=
  𝔼 s, 𝔼 A, |corr T j t s F (emit z s A)|

theorem Anti.mean (hq : q = 2^w) {t : ℕ} (ht : t < w) {j : Pos} {F : Fn}
    (h : Anti j (2^t) F) (z : Shift) (s : K) (T : Rows) :
    (𝔼 A, F (emit z s A)) = 𝔼 A, corr T j t s F (emit z s A) := by
  unfold corr
  rw [expect_comm]
  have he (U : Rows) : (𝔼 A, wave s U * F (act j t U (emit z s A))) =
      𝔼 A, F (emit z s A) :=
    Fintype.expect_equiv ((undo hq ht j U).toPerm _) _ _
      fun A ↦ (h.changed hq ht z s A U).symm
  simp only [he,expect_const (powerset_nonempty T)]

theorem Anti.bound (hq : q = 2^w) {t : ℕ} (ht : t < w) {j : Pos} {F : Fn}
    (h : Anti j (2^t) F) (z : Shift) (T : Rows) :
    (𝔼 s, |𝔼 A, F (emit z s A)|) ≤ mass z T j t F := by
  refine expect_le_expect fun s _ ↦ ?_
  rw [h.mean hq ht z s T]
  exact abs_expect_le _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskWave
