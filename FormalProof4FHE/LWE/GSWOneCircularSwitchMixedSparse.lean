import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedTaylor

/-! # Removing sparse retained-column interactions in aggregate -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
open Restriction Prediction Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters GSWSampling GSWSelfKey GSWQuadraticPreimageGSW


open Extrapolate
variable {n m d : ℕ} (U : Groups n → Groups m) (F : Groups m → ℝ)

noncomputable def avoided (d j : ℕ) (R : Groups m) :=
  ∑ C, Interaction.coeff F C * (1 - rate U d C) ^ j * monomialAt C R

theorem recur (hd : d ≤ n) (j : ℕ) (R : Groups m) :
    avoided U F d (j+1) R = 𝔼 S ∈ Interaction.layer n d, avoided U F d j (R \ U S) := by
  have hn : (Interaction.layer n d).Nonempty := by
    rw [← Finset.card_pos,Interaction.count]
    exact Nat.choose_pos hd
  have he (C : Groups m) (S : Groups n) :
      monomialAt C (R \ U S) = (1 - touch U C S) * monomialAt C R := by
    have hx : C ⊆ R \ U S ↔ C ⊆ R ∧ Disjoint C (U S) := by
      simp [Finset.subset_iff,Finset.disjoint_left,forall_and]
    by_cases hc : C ⊆ R <;> by_cases hu : Disjoint C (U S) <;>
      simp [monomialAt,touch,hx,hc,hu]
  unfold avoided
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp_rw [he]
  rw [← Finset.mul_expect,← Finset.expect_mul,Finset.expect_sub_distrib,Finset.expect_const hn,
    ← rate,pow_succ]
  ring

theorem after {b : ℝ} (hd : d ≤ n)
    (hf : ∀ S ∈ Interaction.layer n d, ∀ R : Groups m, Disjoint R (U S) → |F R| ≤ b)
    (j : ℕ) (R : Groups m) (hh : 0 < j ∨
      ∃ S ∈ Interaction.layer n d, Disjoint R (U S)) :
    |avoided U F d j R| ≤ b := by
  induction j generalizing R with
  | zero =>
    obtain ⟨S,hs,h⟩ := hh.resolve_left (by omega)
    simp only [avoided,pow_zero,mul_one,← Interaction.expand]
    exact hf S hs R h
  | succ j ih =>
    have hn : (Interaction.layer n d).Nonempty := by
      rw [← Finset.card_pos,Interaction.count]
      exact Nat.choose_pos hd
    rw [recur U F hd]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le hn fun S hs ↦ ?_)
    exact ih _ (.inr ⟨S,hs,Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2⟩)

theorem center (F : ℕ → ℝ) {r : ℕ} (hr : 0 < r) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ j, 1 ≤ j → |F j| ≤ b) :
    |F 0 - GridRecursion.average r F| ≤ ((2*r+1 : ℕ) : ℝ) * b := by
  let G := fun j ↦ F j - if j = 0 then F 0 else 0
  have he : Extrapolate.difference 1 r G =
      Extrapolate.difference 1 r F - (-1:ℝ)^r * F 0 := by
    change Sides.line r (fun i ↦ F (node 1 r i) - if node 1 r i = 0 then F 0 else 0) = _
    rw [Sides.line_sub,← Sides.center]
    congr 1
    apply Sides.line_congr
    intro i hi
    by_cases hu : i = r
    · simp [hu,node_center]
    · simp [hu,show node 1 r i ≠ 0 from Nat.ne_of_gt (node_range hi hu).1]
  have hh := Extrapolate.approximation 1 r G 0 (by simpa using hr) b (by
    intro i hi
    rw [Polynomial.eval_zero,sub_zero]
    by_cases hu : i = r
    · simpa [G,hu,node_center] using hb
    obtain ⟨hj,hj'⟩ := node_range (d := 1) hi hu
    simp only [G,ite_eq_right (Nat.ne_of_gt hj),sub_zero]
    exact hf _ hj)
  have hs : (-1:ℝ)^r * Extrapolate.difference 1 r G = GridRecursion.average r F - F 0 := by
    rw [he,mul_sub,← mul_assoc,← mul_pow,GridRecursion.average]
    simp
  rw [abs_sub_comm,← hs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hh


noncomputable def weightSum (d r : ℕ) :=
  ∑ C, Interaction.coeff F C * factor r (rate U d C)

theorem close {b : ℝ} (hb : 0 ≤ b) (hd : d ≤ n)
    (hf : ∀ S ∈ Interaction.layer n d, ∀ R : Groups m, Disjoint R (U S) → |F R| ≤ b)
    {r : ℕ} (hr : 0 < r) :
    |F Finset.univ - weightSum U F d r| ≤ ((2*r+1 : ℕ) : ℝ) * b := by
  let G := fun j ↦ avoided U F d j Finset.univ
  have he : G 0 = F Finset.univ := by
    simp only [G,avoided,pow_zero,mul_one,← Interaction.expand]
  have hw : GridRecursion.average r G = weightSum U F d r := by
    have hg (j : ℕ) : G j = ∑ C, Interaction.coeff F C * (1-rate U d C)^j := by
      simp [G,avoided,monomialAt]
    change (-1:ℝ)^r * Sides.line r (fun i ↦ G (node 1 r i)) = _
    simp_rw [hg]
    rw [Sides.line_weighted r (Interaction.coeff F)
      (fun C i ↦ (1-rate U d C)^(node 1 r i)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_left_comm]
    rfl
  rw [← he,← hw]
  exact center _ hr hb fun j hj ↦ after U F hd hf j _ (.inl hj)

noncomputable def above (d r h : ℕ) :=
  ∑ C ∈ (Internal.Shuffle.small m h)ᶜ, Interaction.coeff F C * factor r (rate U d C)

theorem trim {u h : ℕ} (hu : 0 < u) (hf : ∀ C, |F C| ≤ 1)
    (hh : ((m+1)*2)^h ≤ 2^u)
    (hs : ∀ C : Groups m, C.card ≤ h → 12 * u * rate U d C ≤ 1) :
    |weightSum U F d (2*u) - above U F d (2*u) h| ≤
      ((2*(2*u)+1 : ℕ) : ℝ) * (1/2:ℝ)^u := by
  unfold weightSum above
  rw [← Finset.sum_add_sum_compl (Internal.Shuffle.small m h),add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let B := ((2*(2*u)+1 : ℕ) : ℝ) * (1/2:ℝ)^(2*u)
  refine (Finset.sum_le_sum (g := fun C ↦ |Interaction.coeff F C| * B)
    (fun C hc ↦ ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (suppression (interval _ _ _) hu (hs C (Finset.mem_filter.mp hc).2)) (abs_nonneg _)
  rw [← Finset.sum_mul]
  have hm : ∑ C ∈ Internal.Shuffle.small m h, |Interaction.coeff F C| ≤ (2:ℝ)^u :=
    (Internal.Shuffle.small_mass _ hf h).trans (by exact_mod_cast hh)
  refine (mul_le_mul_of_nonneg_right hm (by unfold B; positivity)).trans_eq ?_
  unfold B
  rw [show (1/2:ℝ)^(2*u) = (1/2:ℝ)^u * (1/2:ℝ)^u by rw [two_mul,pow_add]]
  have he : (2:ℝ)^u * (1/2:ℝ)^u = 1 := by rw [← mul_pow]; norm_num
  linear_combination (((2*(2*u)+1 : ℕ) : ℝ) * (1/2:ℝ)^u) * he

def limit (m u : ℕ) := min (u/12) (u / (Nat.log 2 ((m+1)*2)+1))

theorem budget (m u : ℕ) : ((m+1)*2)^limit m u ≤ 2^u := by
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two ((m+1)*2)).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by omega)).mp (min_le_right _ _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid
