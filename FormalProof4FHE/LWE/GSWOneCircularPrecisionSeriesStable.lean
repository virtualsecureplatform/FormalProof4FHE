import FormalProof4FHE.LWE.GSWOneCircularPrecisionBudgetColumn

/-! # From a half shift to all shifts for a stable class of tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionSeries
open PrecisionBudget (needed)
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

open NativeHalf (loss applyTop clean whole even_of_width)
open NativeParity (offset offset_run sum_body shift_diff bound)
open NativePublic (front)

/-! ## Every shift of one response in an interval-noise batch -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {a k : ℕ} {P : Fin m → (BatchTranscript (ZMod q) n m → ProbComp Bool) → Prop}

open NativeWord (ones penalty penalty_large penalty_le)
open NativeParity (step_after top_mean run_range bound_nonneg)
local notation "ε" => (1/2:ℝ)^k

/-- The half-modulus comparison extends to arbitrary shifts when the test
class is closed under changes of the responses and the randomized rotation. -/
structure Stable (a k : ℕ) (P : Pos → Test → Prop) : Prop where
  translate : ∀ {j F}, P j F → ∀ v : Fin m → Q, P j (NativePublic.shift (0,v) F)
  advance : ∀ {j F}, P j F → ∀ R, P j (applyStep R j F)
  compare : ∀ (j : Pos) (s : K) (F : Test), a ≤ (ones s).card → P j F → ∀ χ : ProbComp Q,
    |run χ s 0 F - run χ s 0 (after F j ((q / 2 : ℕ) : Q))| ≤ (1/2:ℝ)^k

theorem fixed (hq : q = 2^w) {L b : ℕ} (hl : L < w) :
    Stable (needed k L b) k
      (PrecisionBudget.Thin (q := q) (n := n) (m := m) w ((L+1)*b)) where
  translate := PrecisionBudget.Thin.shift
  advance := PrecisionBudget.Thin.step hq (by omega)
  compare := PrecisionBudget.compare hq hl

variable (H : Stable a k P) (R t : ℕ)
include H
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n
theorem step_change (hq : q = 2^w) (hw : 0 < w) (j : Pos) (s : K) (hs : a ≤ (ones s).card)
    (F : Test) (hf : P j F) :
    |run µ s 0 F - run µ s 0 (applyStep R j F)| ≤ ε + δ := by
  have he := (even_of_width hq hw).1
  refine (abs_sub_le _ (run µ s 0 (applyTop j F)) _).trans (add_le_add ?_ ?_)
  · rw [top_mean,show ∀ a b : ℝ, a-(a+b)/2=(a-b)/2 by intros; ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [H.compare j s F hs hf µ,show 0 ≤ ε by positivity]
  rw [abs_sub_comm]
  exact whole R he j s 0 (by simp [clean]) F t

theorem iterate (hq : q = 2^w) (hw : 0 < w) (j : Pos) (s : K) (hs : a ≤ (ones s).card)
    (l : ℕ) (z : Q) (hz : 2^l*z = 0) (F : Test) (hf : P j F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (l:ℝ) * (2*ε + 2*δ) := by
  induction l generalizing z F with
  | zero =>
    simp only [pow_zero,one_mul] at hz
    have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    have ha : after F j (0:Q) = F := by funext X; simp [after,hh]
    simp [hz,ha]
  | succ l ih =>
    have hz' : 2^l*(2*z) = 0 := by rw [← mul_assoc,← pow_succ,hz]
    have hi := ih (2*z) hz' _ (H.advance hf R)
    rw [step_after R t (even_of_width hq hw).1] at hi
    have ha := step_change H R t hq hw j s hs F hf
    have hb := step_change H R t hq hw j s hs (after F j z) (H.translate hf (Pi.single j z))
    rw [abs_sub_comm] at hb
    refine (abs_sub_le _ (run µ s 0 (applyStep R j F)) _).trans ?_
    refine (add_le_add ha (abs_sub_le _ (run µ s 0 (applyStep R j (after F j z))) _)).trans ?_
    rw [Nat.cast_succ]
    linarith

theorem one (hq : q = 2^w) (hw : 0 < w) (j : Pos) (s : K) (hs : a ≤ (ones s).card)
    (z : Q) (F : Test) (hf : P j F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (w:ℝ) * (2*ε + 2*δ) := by
  have hh : (2:Q)^w = 0 := by
    have h : ((2^w : ℕ) : Q) = 0 := by rw [← hq,ZMod.natCast_self]
    simpa using h
  exact iterate H R t hq hw j s hs w z (by rw [hh,zero_mul]) F hf

end

/-! ## All shifted columns on a uniform binary secret -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {a k : ℕ} {P : Fin m → (BatchTranscript (ZMod q) n m → ProbComp Bool) → Prop}

open NativeWord (ones penalty penalty_large penalty_le)
open NativeParity (step_after top_mean run_range bound_nonneg)
variable (H : Stable a k P) (R t : ℕ)
include H
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n
local notation "ε" => (1/2:ℝ)^k

theorem batch (hq : q = 2^w) (hw : 0 < w)
    (s : K) (Z : Raw) (F : Test) (hs : a ≤ (ones s).card)
    (hf : ∀ j, offset s Z j ≠ 0 → P j F) :
    |run µ s Z F - run µ s 0 F| ≤ bound R t n m w ε := by
  rw [abs_sub_comm,offset_run µ s Z,sum_body]
  let B := (w:ℝ)*(2*ε + 2*δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  suffices hh : ∀ j : Pos, |run µ s (front j.val (offset s Z)) F -
      run µ s (front (j.val+1) (offset s Z)) F| ≤ B by
    refine (Finset.sum_le_sum fun j _ ↦ hh j).trans ?_
    simp [bound,B]
  intro j
  rw [shift_diff]
  by_cases hj : offset s Z j = 0
  · have ha : after (NativePublic.shift (front j.val (offset s Z)) F) j (0:Q) =
        NativePublic.shift (front j.val (offset s Z)) F := by
      have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
      funext X
      simp [after,hh]
    rw [hj,ha,sub_self,abs_zero]
    unfold B loss
    positivity
  · exact one H R t hq hw j s hs _ _ (H.translate (hf j hj) _)

theorem many (hq : q = 2^w) (hw : 0 < w) (hu : 3*(a + k) ≤ n)
    (Z : K → Raw) (F : K → Test)
    (hf : ∀ s, a ≤ (ones s).card → ∀ j, offset s (Z s) j ≠ 0 →
      P j (F s)) :
    (𝔼 s, |run µ s (Z s) (F s) - run µ s 0 (F s)|) ≤ bound R t n m w ε + ε := by
  have he (s : K) : |run µ s (Z s) (F s) - run µ s 0 (F s)| ≤
      bound R t n m w ε + penalty a s := by
    by_cases hp : a ≤ (ones s).card
    · refine le_add_of_le_of_nonneg (batch H R t hq hw s _ _ hp (hf s hp)) ?_
      unfold penalty
      positivity
    have hh := run_range µ s (Z s) (F s)
    have hg := run_range µ s 0 (F s)
    have ht := bound_nonneg R t n m w (by positivity : 0 ≤ ε)
    have hr := penalty_large s (le_of_not_ge hp)
    exact abs_sub_le_iff.mpr ⟨by linarith [hh.2,hg.1],by linarith [hg.2,hh.1]⟩
  refine (Finset.expect_le_expect fun s _ ↦ he s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (penalty_le hu)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionSeries
