import FormalProof4FHE.LWE.GSWOneCircularSwitchReindexed
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Simultaneous diagonal dominance for sampled fresh-key responses -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

section Sampling
variable {α : Type} [Fintype α] [Nonempty α] {N m : ℕ}

def exchange (i : Fin N) : ((Fin N → α) × α) ≃ ((Fin N → α) × α) where
  toFun u := (Function.update u.1 i u.2,u.1 i)
  invFun u := (Function.update u.1 i u.2,u.1 i)
  left_inv := by rintro ⟨x,a⟩; simp
  right_inv := by rintro ⟨x,a⟩; simp

theorem resample (i : Fin N) (f : (Fin N → α) → ℝ) :
    (𝔼 X, f X) = 𝔼 X, 𝔼 x, f (Function.update X i x) := by
  have h := Fintype.expect_equiv (exchange (α := α) i)
    (fun u ↦ f (Function.update u.1 i u.2)) (fun u ↦ f u.1) (fun _ ↦ rfl)
  simpa only [← Finset.univ_product_univ,Finset.expect_product,
    Finset.expect_const Finset.univ_nonempty] using h.symm

theorem marginal (i : Fin N) (z : α → ℝ) :
    (𝔼 X : Fin N → α, z (X i)) = 𝔼 x, z x := by
  rw [resample i (fun X ↦ z (X i))]
  simp only [Function.update_self,Finset.expect_const Finset.univ_nonempty]

variable (z : α → ℝ) (B : Fin m → α → α → ℝ)

noncomputable def cost (X : Fin N → α) (i : Fin N) :=
  ∑ j ∈ Finset.univ.erase i, ∑ a, |B a (X i) (X j)|

theorem cost_bound {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ a y, (𝔼 x, |B a x y|) ≤ ε) (i : Fin N) :
    (𝔼 X, cost B X i) ≤ (N:ℝ) * (m * ε) := by
  rw [resample i (fun X ↦ cost B X i)]
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
  simp only [cost,Finset.expect_sum_comm]
  refine le_trans (b := ∑ _j ∈ Finset.univ.erase i, ∑ _a : Fin m, ε)
    (Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun a _ ↦ ?_) ?_
  · simp only [Function.update_self,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact hb a _
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ he)).trans (by simp)

noncomputable def keep (X : Fin N → α) :=
  Finset.univ.filter fun i ↦ 2 * cost B X i < |z (X i)|

noncomputable def part (X : Fin N → α) (i : Fin N) :=
  if i ∈ keep z B X then z (X i) else 0

theorem error {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ a y, (𝔼 x, |B a x y|) ≤ ε) (i : Fin N) :
    |(𝔼 x, z x) - 𝔼 X, part z B X i| ≤ 2 * (N * (m * ε)) := by
  rw [← marginal i z,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (cost_bound B he hb i) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun X _ ↦ ?_
  unfold part
  split
  · rw [sub_self,abs_zero]; unfold cost; positivity
  next h =>
    rw [sub_zero]
    simpa [keep] using h

omit [Fintype α] [Nonempty α] in
/-- Even independent choices for each entry and an additional row error
of half the diagonal magnitude preserve invertibility. -/
theorem robust (hd : ∀ a x, B a x x = z x)
    (X : Fin N → α) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι ↪ Fin N) (hf : ∀ i, f i ∈ keep z B X) (pick : ι → ι → Fin m)
    (E : Matrix ι ι ℝ) (he : ∀ i, 2 * ∑ j, |E i j| ≤ |z (X (f i))|) :
    (Matrix.of (fun i j ↦ B (pick i j) (X (f i)) (X (f j))) + E).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hk := (Finset.mem_filter.mp (hf i)).2
  have hrow : ∑ j ∈ Finset.univ.erase i, |B (pick i j) (X (f i)) (X (f j))| ≤
      cost B X (f i) := by
    let F := fun j ↦ ∑ a, |B a (X (f i)) (X j)|
    refine le_trans (b := ∑ j ∈ Finset.univ.erase i, F (f j))
      (Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
        (f := fun a ↦ |B a (X (f i)) (X (f j))|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (pick i j))) ?_
    rw [← Finset.sum_map]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp ht).1 (f.injective h),Finset.mem_univ _⟩
  have herr := he i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at herr
  simp only [Matrix.add_apply,Matrix.of_apply,Real.norm_eq_abs,hd]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ abs_add_le _ _) ?_
  rw [Finset.sum_add_distrib]
  have hdiag := abs_sub_abs_le_abs_sub (z (X (f i))) (-E i i)
  rw [abs_neg,sub_neg_eq_add] at hdiag
  linarith

end Sampling

variable {q n d m : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)

structure Menu (g : GSWGadget.Parameters q) (n p m : ℕ) where
  table : Fin m → Bits n → BatchTranscript (ZMod q) n (errorCount g n p)
  anchor : ∀ a r, phase g p (table a r) r = -reset g p r

def constant : Menu g n p 1 where
  table := fun _ r ↦ (0,-reset g p r)
  anchor := by intro a r; simp [phase]

variable (T : Menu g n p m) (b : Bits (n-d))

noncomputable def diag (x : Bits d) :=
  response g p χ D (join e Bool (x,b)) 0

noncomputable def entry (a : Fin m) (x y : Bits d) :=
  affine g p χ D (T.table a (join e Bool (y,b))) (join e Bool (x,b))

theorem anchored (a : Fin m) (x : Bits d) :
    entry g p χ D e T b a x x = diag g p χ D e b x := by
  rw [entry,affine,T.anchor,neg_add_cancel,diag]

theorem column {ε : ℝ} (hc : Controlled g p e χ D ε) (a : Fin m) (y : Bits d) :
    (𝔼 x, |entry g p χ D e T b a x y|) ≤ ε := by
  simp_rw [entry,Edges.restrict]
  exact exterior_bound _ _ _ _ _ hc _ _

noncomputable def retained (N : ℕ) :=
  |𝔼 c, 𝔼 i : Fin N, 𝔼 X, part (diag g p χ D e c) (entry g p χ D e T c) X i|

theorem comparison {ε : ℝ} (hc : Controlled g p e χ D ε) (N : ℕ) [NeZero N] :
    |advantage g n p χ D - retained g p χ D e T N| ≤ 2 * (N * (m * ε)) := by
  have he := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans (hc 0 0)
  rw [genuine_gap,exterior_mean e,retained]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  have h (z : ℝ) (f : Fin N → ℝ) : z - (𝔼 i, f i) = 𝔼 i, (z - f i) := by
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [h]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ error (diag g p χ D e c) _ he (column g p χ D e T c hc) i)

theorem shifted_entry (R rounds : ℕ) (x y : Bits d) :
    let r := join e Bool (x,b)
    let t := join e Bool (y,b)
    entry g p (UniformInterval.sample q R rounds) D e (constant g p) b 0 x y =
      shifted g p R rounds D r (Parity.combine r t) := by
  intro r t
  have hx : Parity.combine r (Parity.combine r t) = t := by funext i; simp [Parity.combine]
  rw [shifted,hx]
  simp [entry,constant,affine,phase,gap,r,t]

theorem robust_sample {N : ℕ} (X : Fin N → Bits d)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι ↪ Fin N)
    (hf : ∀ i, f i ∈ keep (diag g p χ D e b) (entry g p χ D e T b) X)
    (pick : ι → ι → Fin m) (E : Matrix ι ι ℝ)
    (he : ∀ i, 2 * ∑ j, |E i j| ≤ |diag g p χ D e b (X (f i))|) :
    (Matrix.of (fun i j ↦ entry g p χ D e T b (pick i j) (X (f i)) (X (f j))) + E).det ≠ 0 :=
  robust _ _ (anchored g p χ D e T b) X f hf pick E he

noncomputable def large (N K : ℕ) :=
  |𝔼 c, 𝔼 X : Fin N → Bits d,
    (if K < (keep (diag g p χ D e c) (entry g p χ D e T c) X).card then
      𝔼 i, part (diag g p χ D e c) (entry g p χ D e T c) X i else 0)|

theorem prune (N K : ℕ) :
    |retained g p χ D e T N - large g p χ D e T N K| ≤ (K : ℝ) / N := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_)
  rw [Finset.expect_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_)
  split
  · rw [sub_self,abs_zero]; positivity
  next h =>
    rw [sub_zero,Fintype.expect_eq_sum_div_card,Fintype.card_fin,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (N:ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    let A := keep (diag g p χ D e c) (entry g p χ D e T c) X
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i : Fin N, if i ∈ A then (1:ℝ) else 0)
      (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · change |if i ∈ A then diag g p χ D e c (X i) else 0| ≤ _
      split
      · have hp (Y : ProbComp Bool) : (Pr[= true | Y]).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
        unfold diag response complete score
        rw [abs_sub_le_iff]
        exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
          (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩
      simp
    have hk : A.card ≤ K := le_of_not_gt h
    simpa using (show (A.card:ℝ) ≤ K by exact_mod_cast hk)

/-- Each sampled square above the given order admits some choices of
anchored phases and some row perturbation making it singular. -/
def compressible (K : ℕ) : Prop :=
  ∀ (c : Bits (n-d)) (N : ℕ) (X : Fin N → Bits d) (A : Finset (Fin N)), K < A.card →
    ∃ (pick : A → A → Fin m) (E : Matrix A A ℝ),
      (∀ i : A, 2 * ∑ j, |E i j| ≤ |diag g p χ D e c (X i)|) ∧
      (Matrix.of (fun i j : A ↦ entry g p χ D e T c (pick i j) (X i) (X j)) + E).det = 0

theorem vanishing {K H : ℕ} (hp : compressible g p χ D e T H) (hk : H ≤ K) (N : ℕ) :
    large g p χ D e T N K = 0 := by
  have hc (c : Bits (n-d)) (X : Fin N → Bits d) :
      ¬ K < (keep (diag g p χ D e c) (entry g p χ D e T c) X).card := by
    let A := keep (diag g p χ D e c) (entry g p χ D e T c) X
    intro h
    obtain ⟨pick,E,he,hz⟩ := hp c N X A (hk.trans_lt h)
    let f : A ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
    exact robust_sample g p χ D e T c X f (fun i ↦ i.property) pick E he hz
  simp [large,hc]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r W : ℕ → ℕ} {P : Polynomial ℕ}
  (D : ∀ k, ViewObserver k) (L : ∀ k, LayoutAt r k)
  (T : ∀ k, Menu (native k) (dimension k) (publicSamples k) (W k))
  (S : ℕ → ℕ)

noncomputable def target (k : ℕ) :=
  retained (native k) (publicSamples k) (fresh k) (D k) (L k) (T k) (S k)

variable [∀ k, NeZero (S k)]

theorem approximation (hl : Hard r) (hd : Small D P)
    (U V : Polynomial ℕ) (hw : ∀ k, W k ≤ U.eval k) (hs : ∀ k, S k ≤ V.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - target D L T S k|) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn : negligible (fun k ↦ ENNReal.ofReal (max (ε k) 0)) := by
    simpa [ENNReal.ofReal_max] using hε
  refine negligible_of_le ?_ (negligible_polynomial_mul hn (2 * V * U))
  intro k
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_ofNat,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ max (ε k) 0 := le_max_right _ _
  have hu : Controlled (native k) (publicSamples k) (L k) (fresh k) (D k) (max (ε k) 0) := by
    intro a t
    exact (hc k _ (hd k) _ (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)).trans (le_max_left _ _)
  refine (comparison _ _ _ _ _ (T k) hu (S k)).trans ?_
  gcongr
  · exact hs k
  · exact hw k

theorem circular_iff (hl : Hard r) (hd : Small D P)
    (U V : Polynomial ℕ) (hw : ∀ k, W k ≤ U.eval k) (hs : ∀ k, S k ≤ V.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D L T S k)) := by
  have h := approximation D L T S hl hd U V hw hs
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem sizes {a : ℕ → ℝ} (ha : negligible (fun k ↦ ENNReal.ofReal (a k))) :
    ∃ F : ℕ → ℕ, (∀ k, NeZero (F k)) ∧
      negligible (fun k ↦ ENNReal.ofReal (1 / (F k:ℝ))) ∧
      negligible (fun k ↦ ENNReal.ofReal ((F k:ℝ) * max (a k) 0)) := by
  let u (k : ℕ) := max (a k) 0 + (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < u k :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity)
  have hn : negligible (fun k ↦ ENNReal.ofReal (u k)) := by
    have hm : negligible (fun k ↦ ENNReal.ofReal (max (a k) 0)) := by
      simpa [ENNReal.ofReal_max] using ha
    exact negligible_ofReal_add hm DiscreteGaussianTail.half_pow_negligible
  have hr : negligible (fun k ↦ ENNReal.ofReal (Real.sqrt (u k))) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    simp_rw [Real.sq_sqrt (hp _).le]
    exact hn
  let F (k : ℕ) := ⌈1 / Real.sqrt (u k)⌉₊
  have hs (k : ℕ) : 0 < Real.sqrt (u k) := Real.sqrt_pos.mpr (hp k)
  have hl (k : ℕ) : 1 / Real.sqrt (u k) ≤ (F k : ℝ) := Nat.le_ceil _
  have hf (k : ℕ) : 0 < (F k:ℝ) := (one_div_pos.mpr (hs k)).trans_le (hl k)
  refine ⟨F,fun k ↦ ⟨Nat.ne_of_gt (by exact_mod_cast hf k)⟩,?_,?_⟩
  · refine negligible_of_le ?_ hr
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (hf k),mul_comm]
    exact (div_le_iff₀ (hs k)).mp (hl k)
  refine negligible_of_le ?_ (negligible_ofReal_add hr hn)
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hu : (F k:ℝ) ≤ 1 / Real.sqrt (u k) + 1 :=
    (Nat.ceil_lt_add_one (one_div_pos.mpr (hs k)).le).le
  calc
    _ ≤ (1 / Real.sqrt (u k) + 1) * u k := mul_le_mul hu
      (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
      ((hf k).le.trans hu)
    _ = _ := by
      rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,div_eq_iff (hs k).ne' |>.mpr
        (show u k = Real.sqrt (u k) * Real.sqrt (u k) by rw [Real.mul_self_sqrt (hp k).le])]

noncomputable def remainder (F K : ℕ → ℕ) (k : ℕ) :=
  large (native k) (publicSamples k) (fresh k) (D k) (L k) (T k) (F k) (K k)

/-- The sample size and minimum surviving order both outrun every polynomial.
Neither size enters a circuit submitted to the LWE assumption. -/
theorem large_iff (hl : Hard r) (hd : Small D P)
    (U : Polynomial ℕ) (hw : ∀ k, W k ≤ U.eval k) :
    ∃ F K : ℕ → ℕ, (∀ k, NeZero (F k)) ∧ (∀ k, NeZero (K k)) ∧
      negligible (fun k ↦ ENNReal.ofReal (1 / (F k:ℝ))) ∧
      negligible (fun k ↦ ENNReal.ofReal (1 / (K k:ℝ))) ∧
      (negligible (fun k ↦ ENNReal.ofReal
        (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
       negligible (fun k ↦ ENNReal.ofReal (remainder D L T F K k))) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  obtain ⟨F,hF,hf,ha⟩ := sizes hε
  obtain ⟨K,hK,hk,hb⟩ := sizes hf
  refine ⟨F,K,hF,hK,hf,hk,?_⟩
  have h : negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        remainder D L T F K k|) := by
    have hm : negligible (fun k ↦ ENNReal.ofReal (2 * (F k * (W k * max (ε k) 0)))) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul ha (2 * U))
      intro k
      rw [Polynomial.eval_mul,Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat,
        mul_assoc,mul_left_comm (F k:ℝ)]
      apply ENNReal.ofReal_le_ofReal
      have he : 0 ≤ max (ε k) 0 := le_max_right _ _
      gcongr
      exact hw k
    refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
    intro k
    have hu : Controlled (native k) (publicSamples k) (L k) (fresh k) (D k) (max (ε k) 0) := by
      intro a t
      exact (hc k _ (hd k) _ (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)).trans (le_max_left _ _)
    apply ENNReal.ofReal_le_ofReal
    refine (abs_sub_le _ _ _).trans (add_le_add
      (comparison _ _ _ _ _ (T k) hu (F k)) ((prune _ _ _ _ _ _ _ (K k)).trans ?_))
    rw [max_eq_left (by positivity : (0:ℝ) ≤ 1 / (F k:ℝ)),← div_eq_mul_one_div]
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem security (hl : Hard r) (hd : Small D P)
    (U B : Polynomial ℕ) (hw : ∀ k, W k ≤ U.eval k)
    (hb : ∀ᶠ k in Filter.atTop, compressible (native k) (publicSamples k)
      (fresh k) (D k) (L k) (T k) (B.eval k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨F,K,_,hK,_,hk,hi⟩ := large_iff D L T hl hd U hw
  apply hi.mpr
  have hz := (negligible_polynomial_mul hk B) 0
  simp only [pow_zero,one_mul] at hz
  refine negligible_of_eventuallyLE ?_ hk
  filter_upwards [hb,hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k h hlt
  have hpos : (0:ℝ) < K k := by exact_mod_cast Nat.pos_of_ne_zero (hK k).out
  have hbk : B.eval k ≤ K k := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← div_eq_mul_one_div] at hlt
    have hu : ((B.eval k : ℕ) : ℝ) / K k ≤ 1 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hlt.le)
    rw [div_le_iff₀ hpos,one_mul] at hu
    exact_mod_cast hu
  rw [remainder,vanishing _ _ _ _ _ _ h hbk,ENNReal.ofReal_zero]
  exact bot_le

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance
