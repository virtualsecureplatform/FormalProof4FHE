import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryControls
import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedSweepCoverage

/-! # Simultaneous agreement on every small set of secret indices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryTemplates
open Prediction
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep.Growing (half)

theorem product {I X : Type} [DecidableEq I] [Fintype I] [Fintype X] (F : I → X → ℝ) :
    (𝔼 a : I → X, ∏ i, F i (a i)) = ∏ i, 𝔼 x, F i x := by
  simp only [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum F,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

variable {n : ℕ} (s : Bits n) (T : Finset (Fin n))

def Agree (a : Bits n) := ∀ i ∈ T, a i = s i

noncomputable def miss (a : Bits n) : ℝ := if Agree s T a then 0 else 1

theorem rate : (𝔼 a, miss s T a) = 1 - (1/2:ℝ)^T.card := by
  let F := fun i b ↦ if i ∈ T then (if b = s i then (1:ℝ) else 0) else 1
  have h (a : Bits n) : miss s T a = 1 - ∏ i, F i (a i) := by
    unfold miss
    split
    next he =>
      have hh (i) : F i (a i) = 1 := by
        by_cases hi : i ∈ T
        · simp [F,hi,he i hi]
        simp [F,hi]
      simp [hh]
    next he =>
      unfold Agree at he
      push Not at he
      obtain ⟨i,hi,hne⟩ := he
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F,hi,hne]),sub_zero]
  have ht (i : Fin n) : (𝔼 b, F i b) = if i ∈ T then (1/2:ℝ) else 1 := by
    by_cases hi : i ∈ T
    · simp [F,hi]
    simp [F,hi]
  simp only [h,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine (congrArg (fun z : ℝ ↦ 1-z) (product F)).trans ?_
  simp only [ht]
  rw [← Finset.prod_filter]
  simp

def length (n d : ℕ) := d * (n+n+1)

noncomputable def bad (d : ℕ) (a : Fin (length n d) → Bits n) : ℝ :=
  if 2^T.card ≤ d then ∏ l, miss s T (a l) else 0

theorem small (d : ℕ) : (𝔼 a, bad s T d a) ≤ (1/2:ℝ)^(n+n+1) := by
  by_cases h : 2^T.card ≤ d
  · simp only [bad,h,ite_true]
    refine (product (fun _ : Fin (length n d) ↦ miss s T)).le.trans ?_
    simp only [rate,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [length,pow_mul]
    apply pow_le_pow_left₀
    · exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _
    apply half
    · exact ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
        sub_le_self _ (by positivity)⟩
    rw [sub_sub_cancel,one_div,inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]
    exact_mod_cast h
  simp only [bad,h,ite_false,Finset.expect_const Finset.univ_nonempty]
  positivity

theorem family (n d : ℕ) :
    ∃ a : Fin (length n d) → Bits n,
      ∀ (s : Bits n) (T : Finset (Fin n)), 2^T.card ≤ d → ∃ l, Agree s T (a l) := by
  let cost := fun a : Fin (length n d) → Bits n ↦ ∑ s : Bits n, ∑ T, bad s T d a
  have he : (𝔼 a, cost a) < 1 := by
    unfold cost
    rw [Finset.expect_sum_comm]
    refine lt_of_le_of_lt (b := ∑ _ : Bits n, ∑ _ : Finset (Fin n), (1/2:ℝ)^(n+n+1))
      (Finset.sum_le_sum fun s _ ↦ ?_) ?_
    · rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun T _ ↦ small s T d
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Bits,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc,← pow_add,pow_succ,← mul_assoc,← mul_pow]
    norm_num
  have hn (a : Fin (length n d) → Bits n) (s : Bits n) (T : Finset (Fin n)) :
      0 ≤ bad s T d a := by
    unfold bad
    split
    · refine Finset.prod_nonneg fun l _ ↦ ?_
      unfold miss; split <;> norm_num
    exact le_rfl
  by_contra! h
  apply he.not_ge
  refine Finset.le_expect Finset.univ_nonempty fun a _ ↦ ?_
  obtain ⟨s,T,ht,ha⟩ := h a
  unfold cost
  refine le_trans ?_ (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun U _ ↦ hn a u U)
    (Finset.mem_univ s))
  refine le_trans ?_ (Finset.single_le_sum (fun U _ ↦ hn a s U) (Finset.mem_univ T))
  simp [bad,ht,miss,ha]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryTemplates
