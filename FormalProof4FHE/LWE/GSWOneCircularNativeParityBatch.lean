import FormalProof4FHE.LWE.GSWOneCircularNativeParityColumn

/-! # Fixed-secret shifts of an entire batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativeHalf (after applyStep halve roll)
open BooleanRestriction (Short Formula Average bitValue Tape sample)

/-! ## Arbitrary shifts of one response at a fixed secret -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
open NativePublic (run)

open NativeHalf (loss applyTop clean whole equivariant even_of_width)
variable [NeZero q] (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n

theorem top_mean (j : Pos) (s : K) (F : Test) :
    run µ s 0 (applyTop j F) =
      (run µ s 0 F + run µ s 0 (after F j highBit)) / 2 := by
  have ha (X : Raw) : Pr[= true | applyTop j F X].toReal =
      (Pr[= true | F X].toReal + Pr[= true | after F j highBit X].toReal) / 2 := by
    simp only [applyTop,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rw [NativeColumn.fair_coin false]
    have hb : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    simp [hb,after]
  simp only [run,score,PartialSearch.event,ha,div_eq_inv_mul,expectation_const_mul,expectation_add]

theorem step_change (he : q = 2*H) (j : Pos) (s : K) (e : Sel) (hs : ∀ i, s (e i) = true)
    (F : Test) (hf : Quiet j e ε F) :
    |run µ s 0 F - run µ s 0 (applyStep R j F)| ≤ ε + δ := by
  refine (abs_sub_le _ (run µ s 0 (applyTop j F)) _).trans (add_le_add ?_ ?_)
  · rw [top_mean,show ∀ a b : ℝ, a-(a+b)/2=(a-b)/2 by intros; ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [compare_top he µ j s e hs F hf]
  rw [abs_sub_comm]
  exact whole R he j s 0 (by simp [clean]) F t

theorem step_after (he : q = 2*H) (j : Pos) (s : K) (z : Q) (F : Test) :
    run µ s 0 (after (applyStep R j F) j (2*z)) =
      run µ s 0 (applyStep R j (after F j z)) := by
  simp only [run,score,PartialSearch.event]
  exact congrArg (expectation _) (funext fun _ ↦ equivariant R he j z F _)

theorem iterate (he : q = 2*H) (j : Pos) (s : K) (e : Sel) (hs : ∀ i, s (e i) = true)
    (l : ℕ) (z : Q) (hz : 2^l*z = 0) (F : Test) (hf : Quiet j e ε F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (l:ℝ) * (2*ε + 2*δ) := by
  induction l generalizing z F with
  | zero =>
    simp only [pow_zero,one_mul] at hz
    have hh : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    have ha : after F j (0:Q) = F := by funext X; simp [after,hh]
    simp [hz,ha]
  | succ l ih =>
    have hz' : 2^l*(2*z) = 0 := by rw [← mul_assoc,← pow_succ,hz]
    have hi := ih (2*z) hz' _ (hf.step R j)
    rw [step_after R t he] at hi
    have ha := step_change R t he j s e hs F hf
    have hb := step_change R t he j s e hs _ (hf.after j z)
    rw [abs_sub_comm] at hb
    refine (abs_sub_le _ (run µ s 0 (applyStep R j F)) _).trans ?_
    refine (add_le_add ha (abs_sub_le _ (run µ s 0 (applyStep R j (after F j z))) _)).trans ?_
    rw [Nat.cast_succ]
    linarith

theorem one {w : ℕ} (hq : q = 2^w) (hw : 0 < w) (j : Pos) (s : K) (e : Sel)
    (hs : ∀ i, s (e i) = true) (z : Q) (F : Test) (hf : Quiet j e ε F) :
    |run µ s 0 F - run µ s 0 (after F j z)| ≤ (w:ℝ) * (2*ε + 2*δ) := by
  have hh : (2:Q)^w = 0 := by
    have h : ((2^w : ℕ) : Q) = 0 := by rw [← hq,ZMod.natCast_self]
    simpa using h
  exact iterate R t (even_of_width hq hw).1 j s e hs w z (by rw [hh,zero_mul]) F hf

end

/-! ## Comparison of fixed-secret batches with arbitrary translations -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
open NativePublic (run)

open NativeHalf (loss applyTop clean whole equivariant even_of_width)
variable [NeZero q] (R t : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => loss R t n

open NativePublic (front front_succ)

def offset (s : K) (Z : Raw) : Body := Z.2 - binaryEmbed s ᵥ* Z.1

omit [NeZero q] in
theorem move_body (s : K) (A : Mask) (v : Body) (Z : Raw) :
    (A,binaryEmbed s ᵥ* A + v) + Z =
      (A + Z.1,binaryEmbed s ᵥ* (A + Z.1) + v) + ((0,offset s Z) : Raw) := by
  rcases Z with ⟨B,w⟩
  simp only [offset,Prod.mk_add_mk,add_zero,vecMul_add]
  congr 1
  abel

theorem offset_run (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test) :
    run χ s Z F = run χ s (0,offset s Z) F := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,move_body s _ _ Z]
  exact Fintype.expect_equiv (Equiv.addRight Z.1) _ _ fun _ ↦ rfl

theorem shift_diff (χ : ProbComp Q) (s : K) (v : Body) (j : Pos) (F : Test) :
    run χ s (front j.val v) F - run χ s (front (j.val+1) v) F =
      run χ s 0 (NativePublic.shift (front j.val v) F) -
      run χ s 0 (after (NativePublic.shift (front j.val v) F) j (v j)) := by
  have he : (bump j (v j) + front j.val v : Raw) = front (j.val+1) v := by
    rw [front_succ,Function.update_eq_self]
  simp only [run,NativePublic.shift,after,add_zero,add_assoc,he]

theorem sum_body (χ : ProbComp Q) (s : K) (v : Body) (F : Test) :
    run χ s 0 F - run χ s (0,v) F =
      ∑ j : Pos, (run χ s (front j.val v) F - run χ s (front (j.val+1) v) F) := by
  have h₀ : (front 0 v : Raw) = 0 := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp [front]
  have h₁ : (front m v : Raw) = (0,v) := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    simp [front]
  have he := Finset.sum_range_sub' (fun i ↦ run χ s (front i v) F) m
  rw [← Fin.sum_univ_eq_sum_range,h₀,h₁] at he
  exact he.symm

noncomputable def bound (n m w : ℕ) (ε : ℝ) :=
  (m:ℝ) * ((w:ℝ)*(2*ε + 2*loss R t n))

theorem bound_nonneg (n m w : ℕ) (hε : 0 ≤ ε) : 0 ≤ bound R t n m w ε := by
  unfold bound loss
  positivity

/-- Only columns with a nonzero phase offset need a mask condition. -/
theorem batch_bound {w : ℕ} (hq : q = 2^w) (hw : 0 < w) (hε : 0 ≤ ε)
    (s : K) (Z : Raw) (F : Test) (u : ℕ)
    (hf : ∀ j, offset s Z j ≠ 0 → ∃ e : Fin u ↪ Fin n,
      (∀ i, s (e i) = true) ∧ Quiet j e ε F) :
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
  · obtain ⟨e,hs,h⟩ := hf j hj
    exact one R t hq hw j s e hs _ _ (h.shift _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeParity
