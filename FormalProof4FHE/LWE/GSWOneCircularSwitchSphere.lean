import FormalProof4FHE.LWE.GSWOneCircularSwitchReindexed

/-! # Hamming spheres of offsets for the genuine stored-key response -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
open Restriction Prediction Interaction

variable {n d j : ℕ}

def indicator (S : Groups n) : Bits n := fun i ↦ decide (i ∈ S)

theorem masks (S : Groups n) (F : Bits n → ℝ) :
    (∑ U ∈ S.powerset, F (indicator U)) = 2^S.card * 𝔼 t, F (Ball.mask S t) := by
  let f := fun p : Groups n × Groups n ↦ indicator (p.1 ∪ p.2)
  let g := fun t : Bits n ↦ (S.filter (fun i ↦ t i), Sᶜ.filter (fun i ↦ t i))
  have he : (∑ p ∈ S.powerset ×ˢ Sᶜ.powerset, F (indicator p.1)) =
      ∑ t : Bits n, F (Ball.mask S t) := by
    refine Finset.sum_bij' (fun p _ ↦ f p) (fun t _ ↦ g t)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩) ?_ ?_ ?_
    · rintro ⟨U,V⟩ hp
      simp only [Finset.mem_product,Finset.mem_powerset] at hp
      ext i <;> simp [f,g,indicator] <;>
        have hu : i ∈ U → i ∈ S := fun e ↦ hp.1 e <;>
        have hv : i ∈ V → i ∉ S := fun e ↦ Finset.mem_compl.mp (hp.2 e) <;> tauto
    · intro t _
      funext i
      by_cases hi : i ∈ S <;> simp [f,g,indicator,hi]
    · rintro ⟨U,V⟩ hp
      simp only [Finset.mem_product,Finset.mem_powerset] at hp
      apply congrArg F
      funext i
      by_cases hi : i ∈ S
      · have hv : i ∉ V := fun he ↦ Finset.mem_compl.mp (hp.2 he) hi
        simp [Ball.mask,f,indicator,hi,hv]
      have hu : i ∉ U := fun he ↦ hi (hp.1 he)
      simp [Ball.mask,indicator,hi,hu]
  rw [Finset.sum_product] at he
  simp only [Finset.sum_const, nsmul_eq_mul,← Finset.mul_sum,Finset.card_powerset,
    Nat.cast_pow,Nat.cast_ofNat] at he
  rw [Fintype.expect_eq_sum_div_card,← he]
  have hc : S.card + Sᶜ.card = n := by simp
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_div_assoc,← mul_assoc,← pow_add,hc]
  field_simp

theorem slice {F : Bits n → ℝ} {b : ℝ} (h : smallOn d b F)
    (S : Groups n) (hs : d ≤ S.card) (j : ℕ) :
    (∑ U ∈ Interaction.layer n j, |F (indicator U)| * monomialAt U S) ≤ 2^S.card * b := by
  have he : (Interaction.layer n j).filter (fun U ↦ U ⊆ S) ⊆ S.powerset := by
    intro U hU
    exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hU).2
  simp only [monomialAt, mul_ite, mul_one, mul_zero,← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ ↦ abs_nonneg _)).trans ?_
  rw [masks S (fun t ↦ |F t|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := Ball.large (fun t ↦ |F t|) Parity.emptyBits S hs b
    (by simpa only [abs_abs,smallOn] using h)
  refine le_trans (le_abs_self _) ?_
  simpa [Ball.probe,Parity.walsh,Parity.bitSign,Parity.emptyBits] using hh

noncomputable def average (F : Bits n → ℝ) (j : ℕ) :=
  Interaction.mean (fun U ↦ F (indicator U)) j

theorem mass {F : Bits n → ℝ} {b : ℝ} (h : smallOn d b F)
    {m : ℕ} (hd : d ≤ m) (hn : m ≤ n) (hj : j ≤ m) :
    (m.choose j : ℝ) * average (fun t ↦ |F t|) j ≤ 2^m * b := by
  have hp : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hq : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
  let H := fun S : Groups n ↦ ∑ U ∈ Interaction.layer n j, |F (indicator U)| * monomialAt U S
  have he : Interaction.mean H m = m.choose j * average (fun t ↦ |F t|) j := by
    have hi (U : Groups n) (hu : U ∈ Interaction.layer n j) :
        (∑ S ∈ Interaction.layer n m, |F (indicator U)| * monomialAt U S) /
          (n.choose m:ℝ) = m.choose j * (|F (indicator U)| / (n.choose j:ℝ)) := by
      rw [← Finset.mul_sum,mul_div_assoc,← Interaction.mean,monomial_mean U _ hn,
        (Finset.mem_powersetCard.mp hu).2]
      ring
    unfold Interaction.mean H average
    rw [Finset.sum_comm,Finset.sum_div]
    simp only [Interaction.mean, Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by simpa only [Finset.sum_div] using hi x hx
  have hb : Interaction.mean H m ≤ 2^m * b := by
    apply (div_le_iff₀ hp).mpr
    refine (Finset.sum_le_sum (s := Interaction.layer n m)
      (g := fun _ ↦ (2:ℝ)^m * b) ?_).trans_eq ?_
    · intro S hs
      have hc := (Finset.mem_powersetCard.mp hs).2
      simpa only [hc] using slice h S (by omega) j
    · rw [Finset.sum_const,Interaction.count,nsmul_eq_mul,mul_comm]
  rw [he] at hb
  exact hb

theorem absolute {F : Bits n → ℝ} {b : ℝ} (h : smallOn d b F)
    (hd : d ≤ 2*j) (hn : 2*j ≤ n) (hj : 4 ≤ j) :
    average (fun t ↦ |F t|) j ≤ j * b := by
  have hr : 0 < (Nat.centralBinom j : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hb := mass h hd hn (by omega : j ≤ 2*j)
  rw [← Nat.centralBinom] at hb
  have hb0 : 0 ≤ b := by
    have hh := h (Prefix.splitAt (show d ≤ n by omega)) Parity.emptyBits
    exact (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans hh
  apply le_of_mul_le_mul_left _ hr
  refine hb.trans ?_
  rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num,← mul_assoc,mul_comm (Nat.centralBinom j : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom j hj).le) hb0

theorem opposite (F : Bits n → ℝ) (hj : j ≤ n) :
    average F j = average (moved F (fun _ ↦ true)) (n-j) := by
  unfold average Interaction.mean
  rw [Nat.choose_symm hj]
  congr 1
  refine Finset.sum_bij' (fun S _ ↦ Sᶜ) (fun S _ ↦ Sᶜ) ?_ ?_
    (fun _ _ ↦ compl_compl _) (fun _ _ ↦ compl_compl _) ?_
  · intro S hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    simp [Interaction.layer,Finset.card_compl,hc]
  · intro S hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    simp [Interaction.layer,Finset.card_compl,hc,Nat.sub_sub_self hj]
  intro S _
  unfold moved
  apply congrArg F
  funext i
  by_cases hi : i ∈ S <;> simp [indicator,Parity.combine,hi]

theorem middle {F : Bits n → ℝ} {b : ℝ} (h : smallOn d b F) (c : Bits n)
    (hj : 4 ≤ min j (n-j)) (hd : d ≤ 2*min j (n-j)) :
    average (fun t ↦ |F (Parity.combine c t)|) j ≤ (min j (n-j) : ℕ) * b := by
  have hh := Flux.shift h c
  by_cases hnj : j ≤ n-j
  · rw [min_eq_left hnj] at *
    exact absolute hh hd (by omega) hj
  rw [min_eq_right (by omega : n-j ≤ j)] at *
  rw [opposite _ (by omega : j ≤ n)]
  exact absolute (Flux.shift hh _) hd (by omega) hj

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Sphere
