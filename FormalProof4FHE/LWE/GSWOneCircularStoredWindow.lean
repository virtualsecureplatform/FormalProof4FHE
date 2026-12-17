import FormalProof4FHE.LWE.GSWOneCircularStoredOverlap

/-! # Exact mismatch counts outside a negligible tail of fair guesses -/

open OracleComp Filter
open scoped FormalProof4FHE ENNReal BigOperators Topology
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.StoredOverlap.Window
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
open MaskCell.Block.TableGame.Shared.Edges.Density.Balance
open Interaction (Groups mean)

noncomputable def prob (d j : ℕ) := (d.choose j : ℝ) / 2^d

theorem prob_nonneg (d j : ℕ) : 0 ≤ prob d j := by unfold prob; positivity

theorem middle (d : ℕ) : 1 / (d+1:ℝ) ≤ prob d (d/2) := by
  unfold prob
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (d.choose _ : ℝ)]
  exact_mod_cast Clique.middle_count d

noncomputable def first (d : ℕ) (τ : ℝ) :=
  Nat.find (show ∃ j, min τ (1 / (d+1:ℝ)) ≤ prob d j from
    ⟨d/2,(min_le_right _ _).trans (middle d)⟩)

theorem first_le (d : ℕ) (τ : ℝ) (j : ℕ) (h : min τ (1 / (d+1:ℝ)) ≤ prob d j) :
    first d τ ≤ j :=
  Nat.find_min' _ h

theorem first_spec (d : ℕ) (τ : ℝ) :
    min τ (1 / (d+1:ℝ)) ≤ prob d (first d τ) := by
  unfold first
  exact Nat.find_spec (p := fun j ↦ min τ (1 / (d+1:ℝ)) ≤ prob d j) _

theorem half (d : ℕ) (τ : ℝ) : first d τ ≤ d/2 :=
  first_le d τ _ ((min_le_right _ _).trans (middle d))

theorem inside (d : ℕ) (τ : ℝ) (j : ℕ) (hl : first d τ ≤ j) (hu : j + first d τ ≤ d) :
    min τ (1 / (d+1:ℝ)) ≤ prob d j := by
  have h (i : ℕ) (hi : first d τ ≤ i) (hs : i ≤ d/2) :
      min τ (1 / (d+1:ℝ)) ≤ prob d i := by
    refine (first_spec d τ).trans ?_
    unfold prob
    gcongr
    induction hi with
    | refl => exact le_rfl
    | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hj : j ≤ d/2
  · exact h j hl hj
  simpa [prob,Nat.choose_symm (show j ≤ d by omega)] using h (d-j) (by omega) (by omega)

noncomputable def tail (d : ℕ) (τ : ℝ) :=
  ∑ j ∈ Finset.range (first d τ), prob d j

theorem tail_le (d : ℕ) (τ : ℝ) (ht : 0 ≤ τ) : tail d τ ≤ d * τ := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (first d τ), τ := by
      apply Finset.sum_le_sum
      intro j hj
      exact le_of_not_gt fun h ↦ (Finset.mem_range.mp hj).not_ge
        (first_le d τ j ((min_le_left _ _).trans h.le))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (half d τ).trans (Nat.div_le_self _ _)) ht

variable {d : ℕ}

theorem slice (F : Bits d → ℝ) (s : Bits d) (j : ℕ) (hj : j ≤ d) :
    prob d j * (mean (fun T ↦ |F (Clique.guessAt s T)|) j)^2 ≤ 𝔼 y, (F y)^2 := by
  let A := Interaction.layer d j
  have hc : (0:ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
  have he : (∑ T ∈ A, |F (Clique.guessAt s T)|)^2 ≤
      (d.choose j:ℝ) * ∑ y, (F y)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1:ℝ))
      (fun T ↦ |F (Clique.guessAt s T)|)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs,
      show A.card = d.choose j from Interaction.count d j] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [← Equiv.sum_comp (Clique.guessAt s)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [Fintype.expect_eq_sum_div_card,prob,mean]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold A at he
  field_simp
  exact he

theorem scaled (τ : ℝ) (ht : 0 < τ) (j : Bits d → ℕ)
    (hl : ∀ s, first d τ ≤ j s) (hu : ∀ s, j s + first d τ ≤ d)
    (F : Bits d → Bits d → ℝ) (h : ∀ y, (𝔼 s, (F s y)^2) ≤ τ^2) :
    (𝔼 s, mean (fun T ↦ |F s (Clique.guessAt s T)|) (j s)) ≤
      Real.sqrt (τ + (d+1:ℝ)*τ^2) := by
  let b := min τ (1 / (d+1:ℝ))
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < b by unfold b; positivity)
  rw [Finset.mul_expect]
  calc
    _ ≤ 𝔼 s, 𝔼 y, (F s y)^2 := by
      refine Finset.expect_le_expect fun s _ ↦ ?_
      refine le_trans ?_ (slice (F s) s (j s) (by have := hu s; omega))
      exact mul_le_mul_of_nonneg_right (inside d τ _ (hl s) (hu s)) (sq_nonneg _)
    _ ≤ τ^2 := by
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun y _ ↦ h y
    _ ≤ _ := by
      unfold b
      rcases le_total τ (1/(d+1:ℝ)) with h₁|h₁
      · rw [min_eq_left h₁,mul_add,← sq]
        exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right h₁,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      linarith

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r : ℕ → ℕ}

theorem polynomial (hr : ∀ k, r k ≤ dimension k) {τ : ℕ → ℝ}
    (hτ : negligible (fun k ↦ ENNReal.ofReal (τ k))) :
    negligible (fun k ↦ ENNReal.ofReal (((r k:ℝ)+1) * τ k)) := by
  let A : Polynomial ℕ := 2 * (Polynomial.X+1)^5 + 1
  refine negligible_of_le ?_ (negligible_polynomial_mul hτ A)
  intro k
  have he : A.eval k = dimension k + 1 := by
    simp [A,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [he,ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,Nat.cast_add,Nat.cast_one]
  gcongr
  exact hr k

def Controlled (P : Polynomial ℕ) (r J : ℕ → ℕ) (η : ℕ → ℝ) :=
  ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
    v X (j : Bits (r k) → ℕ), (∀ s, J k ≤ j s) → (∀ s, j s + J k ≤ r k) →
      (𝔼 s, mean (fun T ↦ |response (native k) (publicSamples k) E (fresh k) D v X s
        (Clique.guessAt s T)|) (j s)) ≤ η k

theorem adaptive (P : Polynomial ℕ) (hl : Hard r) (hr : ∀ k, r k ≤ dimension k) :
    ∃ τ η : ℕ → ℝ, (∀ k, 0 < τ k) ∧ negligible (fun k ↦ ENNReal.ofReal (τ k)) ∧
      negligible (fun k ↦ ENNReal.ofReal (tail (r k) (τ k))) ∧
      negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      Controlled P r (fun k ↦ first (r k) (τ k)) η := by
  obtain ⟨ε,hε,hw⟩ := uniform_square P hl
  let a := fun k ↦ max (ε k) 0 + (1/2:ℝ)^k
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have hn : negligible (fun k ↦ ENNReal.ofReal (a k)) := by
    refine negligible_ofReal_add ?_ DiscreteGaussianTail.half_pow_negligible
    simpa [ENNReal.ofReal_max] using hε
  let τ := fun k ↦ Real.sqrt (a k)
  have hp (k : ℕ) : 0 < τ k := Real.sqrt_pos.mpr (ha k)
  have hs (k : ℕ) : τ k ^ 2 = a k := Real.sq_sqrt (ha k).le
  have ht : negligible (fun k ↦ ENNReal.ofReal (τ k)) := by
    apply SearchFiber.decay_of_square _ (fun k ↦ (hp k).le)
    simp_rw [hs]
    exact hn
  refine ⟨τ,fun k ↦ Real.sqrt (τ k + ((r k:ℝ)+1)*τ k^2),hp,ht,?_,?_,?_⟩
  · refine negligible_of_le ?_ (polynomial hr ht)
    intro k
    exact ENNReal.ofReal_le_ofReal ((tail_le _ _ (hp k).le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hp k).le))
  · apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    have he (k : ℕ) : 0 ≤ τ k + ((r k:ℝ)+1)*τ k^2 :=
      add_nonneg (hp k).le (by positivity)
    simp_rw [Real.sq_sqrt (he _),hs]
    exact negligible_ofReal_add ht (polynomial hr hn)
  intro k D hd E v X j hlo hhi
  apply scaled _ (hp k) j hlo hhi (response (native k) (publicSamples k) E (fresh k) D v X)
  intro y
  simp only [shift,hs]
  exact (hw k D hd E _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))

theorem mass_lower (t : ℕ) (ht : t ≤ d) :
    1 ≤ ((d+1:ℝ)^2 * Overlap.cost (Overlap.layer (Finset.univ : Groups d) t)) *
      prob d ((d-t)/2) := by
  let j := (d-t)/2
  let s : Bits d := fun _ ↦ false
  let L := Overlap.layer (Finset.univ : Groups d) t
  let F : Bits d → ℝ := fun y ↦ if (Clique.guessAt s).symm y ∈ Interaction.layer d j then 1 else 0
  have hn : (d.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by unfold j; omega : j ≤ d)).ne'
  have hm : mean (fun T ↦ |F (Clique.guessAt s T)|) j = 1 := by
    unfold mean
    rw [Finset.sum_congr (s₂ := Interaction.layer d j) (g := fun _ ↦ (1:ℝ)) rfl
      (fun T hT ↦ by simp [F,hT]),Finset.sum_const,Interaction.count,nsmul_eq_mul,mul_one,
      div_self hn]
  have hf : (𝔼 y, (F y)^2) = prob d j := by
    rw [Fintype.expect_eq_sum_div_card,← Equiv.sum_comp (Clique.guessAt s)]
    simp only [F,Equiv.symm_apply_apply,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
      ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ Interaction.layer d j) = Interaction.layer d j by ext; simp]
    simp [Interaction.count,prob,Bits]
  have h₁ : 1 ≤ (d+1:ℝ) * 𝔼 y, |MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap.mix s L y * F y| :=
    hm.ge.trans (exact_count s t ht F)
  have h₂ := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun y ↦ |MaskCell.Block.TableGame.Shared.Edges.Density.Balance.Overlap.mix s L y|) (fun y ↦ |F y|)
  simp only [← abs_mul,sq_abs,norm_eq,hf] at h₂
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₁ 2
  rw [one_pow,mul_pow] at h₃
  rw [mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

theorem cost_bound (t b : ℕ) (ht : t ≤ d) (hb : t^2 ≤ d*b) :
    Overlap.cost (Overlap.layer (Finset.univ : Groups d) t) ≤ (4:ℝ)^b := by
  by_cases hz : d = 0
  · subst d
    have : t = 0 := by omega
    subst t
    exact (Overlap.layer_cost _ 0 (by simp) 0 le_rfl (by norm_num) (by simp)).trans
      (by simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := b))
  have hp : 0 < (d:ℝ) := by positivity
  have hr : (t:ℝ)/d ≤ 1 := by rw [div_le_iff₀ hp,one_mul]; exact_mod_cast ht
  have he : (t:ℝ) ≤ (Finset.univ : Groups d).card * ((t:ℝ)/d) := by
    simp [mul_div_cancel₀ _ hp.ne']
  refine (Overlap.layer_cost _ t (by simpa using ht) _ (by positivity) hr he).trans ?_
  have hx : 1 + (t:ℝ)/d ≤ Real.exp (t/d) := by linarith [Real.add_one_le_exp ((t:ℝ)/d)]
  refine (pow_le_pow_left₀ (by positivity) hx t).trans ?_
  rw [← Real.exp_nat_mul]
  have hs : (t:ℝ) * (t/d) ≤ b := by
    rw [← mul_div_assoc,div_le_iff₀ hp,← sq,mul_comm (b:ℝ)]
    exact_mod_cast hb
  refine (Real.exp_le_exp.mpr hs).trans ?_
  rw [← mul_one (b:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem reach (hr : ∀ k, r k ≤ dimension k) (τ : ℕ → ℝ) (hp : ∀ k, 0 < τ k)
    (ht : negligible (fun k ↦ ENNReal.ofReal (τ k))) (C : ℕ) :
    ∀ᶠ k in atTop, ∀ t : ℕ, t ≤ r k → t^2 ≤ r k * (C * Nat.log 4 (k+1)) →
      first (r k) (τ k) ≤ (r k - t)/2 := by
  let A : Polynomial ℕ := (2 * (Polynomial.X+1)^5 + 1)^2 * (Polynomial.X + 1)^C
  have he (k : ℕ) : A.eval k = (dimension k + 1)^2 * (k+1)^C := by
    simp [A,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  have hn : negligible (fun k ↦ ENNReal.ofReal (((A.eval k : ℕ):ℝ)*τ k)) := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
      negligible_polynomial_mul ht A
  have hs := (negligible_ofReal_iff (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp k).le)).mp hn 0
  simp only [pow_zero,one_mul] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with k hk
  intro t h₁ h₂
  let b := C * Nat.log 4 (k+1)
  have h₃ : (4:ℕ)^b ≤ (k+1)^C := by
    rw [show b = Nat.log 4 (k+1)*C from Nat.mul_comm _ _,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  have h₄ : ((r k:ℝ)+1)^2 * (4:ℝ)^b ≤ (A.eval k : ℕ) := by
    rw [he]
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right (hr k) 1) 2) h₃
  apply first_le
  refine (min_le_left _ _).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((r k:ℝ)+1)^2 * (4:ℝ)^b)
  refine ((mul_le_mul_of_nonneg_right h₄ (hp k).le).trans hk.le).trans ?_
  refine (mass_lower t h₁).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_bound t b h₁ h₂)
    (sq_nonneg _)) (prob_nonneg _ _)

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def prefixSum (j : ℕ) :=
  𝔼 v, 𝔼 X, 𝔼 s, ∑ i ∈ Finset.range j,
    Square.star (fun T ↦ response g p e χ D v X s (Clique.guessAt s T)) i

theorem difference (j : ℕ) (hj : j ≤ d) (δ : ℝ)
    (h : ∀ v X, (𝔼 s, mean (fun T ↦ |response g p e χ D v X s (Clique.guessAt s T)|)
      j) ≤ δ) :
    |advantage g n p χ D - (|prefixSum g p e χ D j|)| ≤ δ := by
  have hh (F : Groups d → ℝ) :
      ∑ i ∈ Finset.range j, Square.star F i = F ∅ - mean F j := by
    have h₀ : ∑ i ∈ Finset.range j, Square.star F i =
        ∑ i ∈ Finset.range j, (mean F i - mean F (i+1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ Square.star_eq F i ?_
      exact (Finset.mem_range.mp hi).trans_le hj
    rw [h₀,Finset.sum_range_sub']
    simp [mean,Interaction.layer]
  have he (s : Bits d) : Clique.guessAt s ∅ = s := by
    funext i
    simp [Clique.guessAt,Parity.flipBy,Parity.combine]
  rw [origin g p e χ D]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [prefixSum,hh,he,Finset.expect_sub_distrib,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (h v X))
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [mean,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg (d.choose j) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)


theorem reduction (P : Polynomial ℕ) (hl : Hard r) (hr : ∀ k, r k ≤ dimension k) :
    ∃ τ : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (tail (r k) (τ k))) ∧
      (∀ C : ℕ, ∀ᶠ k in atTop, ∀ t : ℕ, t ≤ r k → t^2 ≤ r k * (C * Nat.log 4 (k+1)) →
        first (r k) (τ k) ≤ (r k - t)/2) ∧
      ∀ (A : ∀ k, ViewObserver k), Small A P → ∀ (E : ∀ k, LayoutAt r k),
        negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
          (publicSamples k) (fresh k) (A k))) ↔
        negligible (fun k ↦ ENNReal.ofReal
          |prefixSum (native k) (publicSamples k) (E k) (fresh k) (A k) (first (r k) (τ k))|) := by
  obtain ⟨τ,η,hp,ht,hb,hη,h⟩ := adaptive P hl hr
  refine ⟨τ,hb,reach hr τ hp ht,?_⟩
  intro A hd E
  have he (k : ℕ) : |advantage (native k) (dimension k) (publicSamples k) (fresh k) (A k) -
      (|prefixSum (native k) (publicSamples k) (E k) (fresh k) (A k) (first (r k) (τ k))|)| ≤ η k := by
    have hh := half (r k) (τ k)
    refine difference _ _ _ _ _ _ (by omega) _ ?_
    intro v X
    exact h k _ (hd k) (E k) v X (fun _ ↦ first (r k) (τ k)) (fun _ ↦ le_rfl) (fun _ ↦ by dsimp; omega)
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).1])
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hη)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (he k)).2])

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.StoredOverlap.Window
