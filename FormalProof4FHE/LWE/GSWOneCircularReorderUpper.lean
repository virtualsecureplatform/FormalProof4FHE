import FormalProof4FHE.LWE.GSWOneCircularReorderExterior

/-! # A high order estimate in mean absolute value over the secret -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

variable {α : Type} [Fintype α] [Nonempty α] {n d r : ℕ} (F : α → Groups n → ℝ)

theorem layer_l1 (b : ℝ) (hb : ∀ S : Groups n, d ≤ S.card → (𝔼 a, |F a S|) ≤ b)
    (j : ℕ) (hl : d ≤ j) (hu : j ≤ n) : (𝔼 a, |mean (F a) j|) ≤ b := by
  have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hu
  simp only [mean,abs_div,abs_of_pos hn,Fintype.expect_eq_sum_div_card] at *
  simp only [← Finset.sum_div]
  rw [div_right_comm, div_le_iff₀ hn,Finset.sum_div]
  refine le_trans (b := (∑ a, ∑ S ∈ layer n j, |F a S|) / (Fintype.card α : ℝ)) ?_ ?_
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦
      Finset.abs_sum_le_sum_abs _ _) (by positivity)
  rw [Finset.sum_comm,Finset.sum_div]
  refine (Finset.sum_le_sum fun S hS ↦ hb S
    (hl.trans (Finset.mem_powersetCard.mp hS).2.ge)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

noncomputable def upperPart (d r : ℕ) (f : Groups n → ℝ) :=
  (-1 : ℝ)^r * Extrapolate.difference d r (mean (Interaction.high r f))

theorem upper_l1 (hn : d*r^2 ≤ n) (b : ℝ)
    (hb : ∀ S : Groups n, d ≤ S.card → (𝔼 a, |F a S|) ≤ b) :
    (𝔼 a, |F a ∅ - upperPart d r (F a)|) ≤ (2*r : ℝ)*b := by
  let S := (Finset.range (2*r+1)).erase r
  let C := (Nat.centralBinom r : ℝ)
  have hp : 0 < C := by unfold C; exact_mod_cast Nat.centralBinom_pos r
  let T := fun a i ↦ Extrapolate.weight r i * mean (F a) (node d r i)
  have he (a : α) : |F a ∅ - upperPart d r (F a)| = |∑ i ∈ S, T a i| / C := by
    have hr : r ∈ Finset.range (2*r+1) := Finset.mem_range.mpr (by omega)
    have hc : T a r = (-1:ℝ)^r * C * F a ∅ := by
      simp [T, C, Extrapolate.weight, node_center, Nat.centralBinom, mean,layer,
        show 2*r-r=r by omega]
    rw [upperPart, ← cancel (F a) r d hn, Extrapolate.difference,
      ← Finset.sum_erase_add _ (T a) hr, hc, add_div, mul_add,
      show (-1:ℝ)^r * C * F a ∅ / C = (-1:ℝ)^r * F a ∅ by
        rw [mul_right_comm,mul_div_cancel_right₀ _ hp.ne']]
    have hs : (-1:ℝ)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc,hs,one_mul,
      show F a ∅ - ((-1:ℝ)^r * ((∑ i ∈ S, T a i) / C) + F a ∅) = -((-1:ℝ)^r * ((∑ i ∈ S, T a i) / C)) by ring]
    simp [S,abs_mul,abs_pow,abs_div,abs_of_pos hp]
  simp_rw [he]
  refine le_trans (b := 𝔼 a, ∑ i ∈ S, |T a i| / C)
    (Finset.expect_le_expect fun a _ ↦ by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp.le) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _i ∈ S, b) (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hl,hu⟩ := node_range (d := d) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
    have hl1 := layer_l1 F b hb _ hl (hu.trans hn)
    simp only [T,abs_mul,weight_abs,mul_div_assoc,← Finset.mul_expect]
    rw [show (𝔼 a, |mean (F a) (node d r i)| / C) =
        (𝔼 a, |mean (F a) (node d r i)|) / C by
          simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]; rw [div_right_comm]]
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm b]
    exact mul_le_mul (by unfold C; exact_mod_cast Nat.choose_le_centralBinom i r) hl1
      (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) hp.le
  · have hcard : S.card = 2*r := by
      simp [S,Finset.card_erase_of_mem (show r ∈ Finset.range (2*r+1) from
        Finset.mem_range.mpr (by omega))]
    simp [hcard,nsmul_eq_mul]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
