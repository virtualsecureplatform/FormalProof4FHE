import FormalProof4FHE.LWE.GSWOneCircularDirectLayer

/-! # One binary LWE test for all central Hamming layers -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open GSWSampling Interaction Extrapolate

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (d : ℕ)
local notation "M" => errorCount g n p
local notation "L" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (M+M) χ)
local notation "H" => energy χ g p D

def block (b : Bool) (S : Groups n) := if b then Sᶜ else S

theorem oriented (S : Groups n) (b : Bool) :
    average χ g p D (if b then Finset.univ else ∅) S =
      Grid.thin (fun T ↦ H (block b T)) S := by
  cases b
  · simp [average, Grid.thin, face, block]
  let E : Equiv.Perm (Groups n) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  refine Fintype.expect_equiv E _ _ fun T ↦ ?_
  have he : face Finset.univ S T = block true (S ∩ E T) := by
    ext i
    simp [face, E, block]
    tauto
  exact congrArg H he

abbrev Choice (n : ℕ) := Bool × Fin (n+1)

def trial (i : Choice n) : Prefix.Test q d (M+M) :=
  if d ≤ i.2.val then
    uniformTest (fun S ↦ challenge g p D (if i.1 then Finset.univ else ∅) S d)
      i.2.val (Nat.le_of_lt_succ i.2.isLt)
  else fun _ ↦ pure false

def pooled := Color.mix (trial g p D d)

theorem trial_delta (i : Choice n) (hi : d ≤ i.2.val) :
    delta L U (trial g p D d i) =
      mean (Grid.thin (fun T ↦ H (block i.1 T))) i.2.val / 16 := by
  have hz : delta L U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  rw [trial, ite_eq_left hi, ← sub_zero (delta _ _ _), ← hz, uniformTest_eq, mean, mean]
  conv_rhs => rw [div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [hz, sub_zero, identity χ g p D _ S (hi.trans (Finset.mem_powersetCard.mp hS).2.ge),
    oriented]

theorem positive (T : Groups n) : 0 ≤ H T :=
  Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem trial_nonneg (i : Choice n) : 0 ≤ delta L U (trial g p D d i) := by
  by_cases h : d ≤ i.2.val
  · rw [trial_delta χ g p D d i h, mean]
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ positive _ _ _ _ _) (by positivity)) (by norm_num)
  simp [trial, h, delta, score]

theorem pooled_bound (i : Choice n) :
    delta L U (trial g p D d i) ≤
      (2 * ((n:ℝ)+1)) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D d) := by
  rw [advantage_eq_boolDistAdvantage]
  change _ ≤ _ * |delta L U (pooled g p D d)|
  rw [pooled, Color.mix_delta, abs_of_nonneg (Finset.expect_nonneg
    (fun j _ ↦ trial_nonneg χ g p D d j)), Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Choice n) : ℝ) = 2 * ((n:ℝ)+1) := by simp [Choice]
  rw [hc, mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (fun j _ ↦ trial_nonneg χ g p D d j) (Finset.mem_univ i)

noncomputable def budget :=
  32 * ((n:ℝ)+1)^2 * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D d)

theorem half_bound (b : Bool) (t : ℕ) (hd : d ≤ t) (ht : t ≤ n) :
    mean (fun T ↦ H (block b T)) (t/2) ≤ budget χ g p D d := by
  let i : Choice n := (b, ⟨t, by omega⟩)
  have h := pooled_bound χ g p D d i
  rw [trial_delta χ g p D d i hd] at h
  have hc := central (fun T ↦ H (block b T)) (fun _ ↦ positive _ _ _ _ _) t ht
  have he := (div_le_iff₀ (by norm_num : (0:ℝ) < 16)).mp h
  refine hc.trans ?_
  have hn : 0 ≤ mean (Grid.thin (fun T ↦ H (block b T))) t :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      positive _ _ _ _ _) (by positivity)
  exact (mul_le_mul (add_le_add (Nat.cast_le.mpr ht) le_rfl) he hn
    (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq (by unfold budget; ring)

theorem complement (F : Groups n → ℝ) (j : ℕ) (hj : j ≤ n) :
    mean (fun T ↦ F (block true T)) (n-j) = mean F j := by
  rw [mean, mean, Nat.choose_symm hj]
  congr 1
  apply Finset.sum_bij' (fun (T : Groups n) _ ↦ (Tᶜ : Groups n)) (fun (T : Groups n) _ ↦ (Tᶜ : Groups n))
  all_goals simp [layer, Finset.card_compl, block]
  all_goals intros; omega

theorem all_layers (j : ℕ) (hlo : d ≤ 2*j) (hhi : 2*j+d ≤ 2*n) :
    mean H j ≤ budget χ g p D d := by
  by_cases h : 2*j ≤ n
  · simpa [block] using half_bound χ g p D d false (2*j) hlo h
  rw [← complement _ j (by omega)]
  simpa using half_bound χ g p D d true (2*(n-j)) (by omega) (by omega)

theorem curve_sq (j : ℕ) (hlo : d ≤ 2*j) (hhi : 2*j+d ≤ 2*n) :
    (mean (curve g p χ D) j)^2 ≤ budget χ g p D d := by
  refine le_trans ?_ (all_layers χ g p D d j hlo hhi)
  have hp : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ n by omega)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (layer n j) (fun _ ↦ (1:ℝ)) (curve g p χ D)
  simp only [one_mul, one_pow, Finset.sum_const, Interaction.count, nsmul_eq_mul, mul_one] at hs
  rw [mean, mean, div_pow, div_le_div_iff₀ (by positivity) hp]
  have he : (∑ S ∈ layer n j, (curve g p χ D S)^2) ≤ ∑ S ∈ layer n j, H S :=
    Finset.sum_le_sum fun S _ ↦ lower χ g p D S
  calc
    _ ≤ ((n.choose j : ℝ) * ∑ S ∈ layer n j, H S) * n.choose j :=
      mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left he hp.le)) hp.le
    _ = _ := by ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
