import FormalProof4FHE.LWE.GSWOneCircularTangentPooledBound

/-! # Adaptive finite differences along the shared-scalar path -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Curve
open Recycle Prediction Extrapolate

noncomputable def defect (l r : ℕ) (f : ℕ → ℝ) :=
  (-1 : ℝ)^r * Extrapolate.difference l r f

theorem cancel {r : ℕ} (l : ℕ) (f : ℕ → ℝ) (P : Polynomial ℝ)
    (hp : P.natDegree < r) :
    defect l r (fun i ↦ f i - P.eval (i : ℝ)) = defect l r f := by
  simp only [defect, Extrapolate.difference, mul_sub, Finset.sum_sub_distrib,
    annihilate l P hp, sub_zero]

theorem compare {l r : ℕ} (f : ℕ → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hf : ∀ m, l ≤ m → m ≤ l*r^2 → |f m| ≤ ε) :
    |f 0 - defect l r f| ≤ ((2*r+1 : ℕ) : ℝ) * ε := by
  let G := fun i ↦ Extrapolate.weight r i * f (node l r i)
  let B : ℝ := Nat.centralBinom r
  have hb : 0 < B := by unfold B; exact_mod_cast Nat.centralBinom_pos r
  have hc : G r = (-1 : ℝ)^r * B * f 0 := by
    simp [G, B, node_center, Extrapolate.weight, Nat.centralBinom, show 2*r-r=r by omega]
  let S := (Finset.range (2*r+1)).erase r
  have hi : r ∈ Finset.range (2*r+1) := Finset.mem_range.mpr (by omega)
  have hsum : |∑ i ∈ S, G i| ≤ ((2*r+1 : ℕ) : ℝ) * ε * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, mul_comm ε]
    refine (Finset.sum_le_sum (g := fun _ ↦ B * ε) fun i h ↦ ?_).trans ?_
    · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
      have hu := node_range (d := l) (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hne
      unfold G
      rw [abs_mul, weight_abs]
      exact mul_le_mul (by unfold B; exact_mod_cast Nat.choose_le_centralBinom i r)
        (hf _ hu.1 hu.2) (abs_nonneg _) hb.le
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_card (Finset.erase_subset _ _)).trans_eq
      (Finset.card_range _))
  have hs : (-1 : ℝ)^r * (-1 : ℝ)^r = 1 := by rw [← mul_pow]; simp
  have hx : f 0 - defect l r f = -((-1 : ℝ)^r) * ((∑ i ∈ S, G i) / B) := by
    change f 0 - (-1 : ℝ)^r * ((∑ i ∈ Finset.range (2*r+1), G i) / B) = _
    rw [← Finset.sum_erase_add _ _ hi, hc]
    unfold S
    field_simp
    linear_combination -B * f 0 * hs
  rw [hx, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact hsum

variable {q d h : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (hh : h ≤ d)
  (a : ℕ) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
  (l r : Bits d → Vec q d → ℕ)

noncomputable def path (s : Bits d) (w : Vec q d) (m : ℕ) :=
  Twin.bias χ a K s (keep (d-m) w)

noncomputable def remainder :=
  𝔼 s, 𝔼 w, defect (l s w) (r s w) (path χ a K s w)

theorem origin (s : Bits d) (w : Vec q d) :
    path χ a K s w 0 = Twin.bias χ a K s 0 := by
  have hz : keep d w = 0 := by funext i; simp [keep, i.isLt]
  rw [path, Nat.sub_zero, hz]

theorem energy (R : ℕ)
    (low : ∀ s w, h ≤ l s w)
    (order : ∀ s w, r s w ≤ R) :
    (value a χ K 0 - remainder χ a K l r)^2 ≤
      ((2*R+1 : ℕ) : ℝ)^2 * (((d-h+1 : ℕ) : ℝ) * (4 * Block.cost χ hh a K)) := by
  let f := fun (s : Bits d) (w : Vec q d) (j : Fin (d-h+1)) ↦
    Twin.bias χ a K s (keep j.val w)
  have he : (𝔼 j : Fin (d-h+1), Initial.power χ a K j.val) =
      𝔼 s, 𝔼 w, 𝔼 j, (f s w j)^2 := by
    unfold Initial.power
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _
  rw [← Block.exact χ hh a K, he, ← Twin.marginal, remainder, ← Finset.expect_sub_distrib,
    Finset.mul_expect, Finset.mul_expect]
  refine (mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  have ec : (𝔼 _ : Vec q d, Twin.bias χ a K s 0) = Twin.bias χ a K s 0 :=
    Finset.expect_const Finset.univ_nonempty _
  rw [← ec, ← Finset.expect_sub_distrib, Finset.mul_expect, Finset.mul_expect]
  refine (mean_square _).trans (Finset.expect_le_expect fun w _ ↦ ?_)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |f s w i|)
    Finset.univ_nonempty
  have hc := compare (l := l s w) (r := r s w) (path χ a K s w) _ (abs_nonneg (f s w j))
    (fun m hm _ ↦ hj ⟨d-m, by have := low s w; omega⟩ (Finset.mem_univ _))
  rw [origin] at hc
  have hr : ((2*r s w+1 : ℕ) : ℝ) ≤ ((2*R+1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by have := order s w; omega)
  have hb := hc.trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simpa only [Fintype.card_fin] using
    Initial.select (fun i ↦ (f s w i)^2) (fun _ ↦ sq_nonneg _) j

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Block.Curve
