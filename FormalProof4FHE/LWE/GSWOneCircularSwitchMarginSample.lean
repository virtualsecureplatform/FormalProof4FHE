import FormalProof4FHE.LWE.GSWOneCircularSwitchDominance

/-! # Polynomial samples with absolute margins in the conditional response -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {q n d m N : ℕ} [NeZero q]
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (T : Menu g n p m) (b : Bits (n-d))

/-- All entries allow an absolute error, independent of the row.
The principal indices and common sign are chosen before the menu choices. -/
def witness (X : Fin N → Bits d) (K : ℕ) (τ : ℝ) :=
  ∃ (s : ℝ) (f : Fin (K+1) ↪ Fin N), (s = 1 ∨ s = -1) ∧
    (∀ i, τ < s * diag g p χ D e b (X (f i))) ∧
    ∀ (pick : Fin (K+1) → Fin (K+1) → Fin m) (E : Matrix (Fin (K+1)) (Fin (K+1)) ℝ),
      (∀ i j, |E i j| ≤ τ / (2 * ((K:ℝ)+1))) →
      (Matrix.of (fun i j ↦ entry g p χ D e T b (pick i j) (X (f i)) (X (f j))) + E).det ≠ 0

open scoped Classical in
noncomputable def flag (X : Fin N → Bits d) (K : ℕ) (τ : ℝ) : ℝ :=
  if witness g p χ D e T b X K τ then 1 else 0

noncomputable def risk (N K : ℕ) (τ : ℝ) :=
  𝔼 c, 𝔼 X : Fin N → Bits d, flag g p χ D e T c X K τ

local notation "Z" => diag g p χ D e b
local notation "B" => entry g p χ D e T b

theorem extract (X : Fin N → Bits d) (K : ℕ) (τ s : ℝ) (hs : s = 1 ∨ s = -1)
    (h : K < ((keep Z B X).filter fun i ↦ τ < s * Z (X i)).card) :
    witness g p χ D e T b X K τ := by
  obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  let u := (Finset.equivFinOfCardEq he).symm
  let f : Fin (K+1) ↪ Fin N := u.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i) : f i ∈ keep Z B X ∧ τ < s * Z (X (f i)) :=
    Finset.mem_filter.mp (ha (u i).property)
  refine ⟨s,f,hs,fun i ↦ (hf i).2,?_⟩
  intro pick E herr
  apply robust_sample g p χ D e T b X f (fun i ↦ (hf i).1) pick E
  intro i
  have hτ : τ ≤ |Z (X (f i))| := by
    refine (hf i).2.le.trans ?_
    rcases hs with rfl|rfl
    · simpa using le_abs_self (Z (X (f i)))
    simpa using neg_le_abs (Z (X (f i)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun j _ ↦ herr i j)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) hτ
  field_simp

theorem bounded (x : Bits d) : |Z x| ≤ 1 := by
  have hp (Y : ProbComp Bool) : (Pr[= true | Y]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold diag response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

theorem signed [NeZero N] (X : Fin N → Bits d) (K : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    s * (𝔼 i, part Z B X i) ≤ τ + (K:ℝ)/N + flag g p χ D e T b X K τ := by
  classical
  have hu (i : Fin N) : s * Z (X i) ≤ 1 := by
    rcases hs with rfl|rfl
    · simpa using (le_abs_self _).trans (bounded g p χ D e b (X i))
    simpa using (neg_le_abs _).trans (bounded g p χ D e b (X i))
  rw [Finset.mul_expect,flag]
  split
  · refine (Finset.expect_le Finset.univ_nonempty (a := (1:ℝ)) fun i _ ↦ ?_).trans
      (le_add_of_nonneg_left (by positivity))
    unfold part
    split
    · exact hu i
    simp
  next hn =>
    let A := (keep Z B X).filter fun i ↦ τ < s * Z (X i)
    have ha : A.card ≤ K := le_of_not_gt fun h ↦ hn (extract g p χ D e T b X K τ s hs h)
    rw [add_zero]
    refine le_trans (b := 𝔼 i : Fin N, (τ + if i ∈ A then (1:ℝ) else 0))
      (Finset.expect_le_expect fun i _ ↦ ?_) ?_
    · unfold part
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi,ite_eq_left (Finset.mem_filter.mp hi).1]
        exact (hu i).trans (le_add_of_nonneg_left ht)
      rw [ite_eq_right hi,add_zero]
      split
      next hk => exact le_of_not_gt fun h ↦ hi (Finset.mem_filter.mpr ⟨hk,h⟩)
      simpa using ht
    rw [Finset.expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
      Fintype.card_fin]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using (show (A.card:ℝ) ≤ K by exact_mod_cast ha)

theorem estimate (N K : ℕ) [NeZero N] {τ : ℝ} (ht : 0 ≤ τ) :
    retained g p χ D e T N ≤ τ + (K:ℝ)/N + risk g p χ D e T N K τ := by
  have h {α : Type} [Fintype α] [Nonempty α] (a : ℝ) (f : α → ℝ) :
      a + (𝔼 i, f i) = 𝔼 i, (a + f i) := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [retained,risk,h]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun c _ ↦ ?_)
  rw [Finset.expect_comm,h]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun X _ ↦ ?_)
  rw [abs_le]
  constructor
  · linarith [signed g p χ D e T c X K ht (-1) (Or.inr rfl)]
  simpa using signed g p χ D e T c X K ht 1 (Or.inl rfl)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def precision (j k : ℕ) := 1 / ((k:ℝ) + 1)^(j+1)

noncomputable def sample (j : ℕ) (K : Polynomial ℕ) := (K+1) * (Polynomial.X+1)^(j+1)

theorem sample_eval (j : ℕ) (K : Polynomial ℕ) (k : ℕ) :
    (sample j K).eval k = (K.eval k + 1) * (k+1)^(j+1) := by
  simp [sample]

theorem sample_ratio (j : ℕ) (K : Polynomial ℕ) (k : ℕ) :
    ((K.eval k:ℕ):ℝ) / ((sample j K).eval k:ℕ) ≤ precision j k := by
  simp only [sample_eval,precision,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  gcongr
  linarith

theorem decay {f : ℕ → ℝ} (h : ∀ j : ℕ, ∃ a : ℕ → ℝ,
    negligible (fun k ↦ ENNReal.ofReal (a k)) ∧
    ∀ᶠ k in Filter.atTop, f k ≤ a k + 3 * precision j k) :
    negligible (fun k ↦ ENNReal.ofReal (f k)) := by
  intro j
  obtain ⟨a,ha,hf⟩ := h j
  have ht : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (3 * (1 / ((k:ℝ)+1))))
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).const_mul 3)
  have hu := (ha j).add ht
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun k ↦ bot_le) ?_
  filter_upwards [hf] with k hk
  change (k:ℝ≥0∞)^j * ENNReal.ofReal (f k) ≤
    (k:ℝ≥0∞)^j * ENNReal.ofReal (a k) + _
  refine le_trans (mul_le_mul_right (le_trans (ENNReal.ofReal_le_ofReal hk)
    ENNReal.ofReal_add_le) _) ?_
  rw [mul_add]
  apply add_le_add le_rfl
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold precision
  rw [pow_succ]
  have hp : (k:ℝ)^j ≤ ((k:ℝ)+1)^j := by gcongr; linarith
  calc
    _ ≤ ((k:ℝ)+1)^j * (3 * (1 / (((k:ℝ)+1)^j * ((k:ℝ)+1)))) := by gcongr
    _ = _ := by field_simp

variable {r : ℕ → ℕ} {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)

/-- At every inverse polynomial precision a single polynomial order suffices.
The layout, order and menu can all depend on the precision. -/
theorem security (hl : Hard r) (hd : Small D P)
    (h : ∀ j : ℕ, ∃ (K U : Polynomial ℕ) (L : ∀ k, LayoutAt r k)
        (A : ∀ k, Menu (native k) (dimension k) (publicSamples k) (U.eval k)),
      ∀ᶠ k in Filter.atTop, risk (native k) (publicSamples k) (fresh k) (D k)
        (L k) (A k) ((sample j K).eval k) (K.eval k) (precision j k) ≤ precision j k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply decay
  intro j
  obtain ⟨K,U,L,A,hr⟩ := h j
  let S := fun k ↦ (sample j K).eval k
  have : ∀ k, NeZero (S k) := fun k ↦ ⟨by unfold S; rw [sample_eval]; positivity⟩
  have ha := Dominance.approximation D L A S hl hd U (sample j K)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine ⟨_,ha,?_⟩
  filter_upwards [hr] with k hk
  have ht : 0 ≤ precision j k := by unfold precision; positivity
  have hb := estimate (native k) (publicSamples k) (fresh k) (D k)
    (L k) (A k) (S k) (K.eval k) ht
  have hu : target D L A S k ≤ 3 * precision j k := by
    unfold target
    unfold S at *
    linarith [sample_ratio j K k]
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl hu)

section Empirical

theorem variance {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (R : ℕ) [NeZero R] :
    (𝔼 X : Fin R → Ω, ((𝔼 i, f (X i)) - 𝔼 x, f x)^2) ≤ 4 / R := by
  let u := fun x ↦ f x - 𝔼 y, f y
  have hz : (𝔼 x, u x) = 0 := by simp [u,Finset.expect_sub_distrib]
  have hh (x) : (u x)^2 ≤ 4 := by
    have he : |𝔼 y, f y| ≤ 1 :=
      (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ hf y)
    have ha : |u x| ≤ 2 := (abs_sub _ _).trans (by linarith [hf x])
    nlinarith [sq_abs (u x),abs_nonneg (u x)]
  have hp (i j : Fin R) : (𝔼 X : Fin R → Ω, u (X i) * u (X j)) ≤
      if i = j then (4:ℝ) else 0 := by
    split
    next he =>
      subst j
      exact Finset.expect_le Finset.univ_nonempty fun X _ ↦ by simpa [sq] using hh (X i)
    next he =>
      rw [resample i (fun X ↦ u (X i) * u (X j))]
      simp only [Function.update_self,Function.update_of_ne (Ne.symm he),← Finset.expect_mul,
        hz,zero_mul,Finset.expect_const Finset.univ_nonempty,le_refl]
  have hu (X : Fin R → Ω) : ((𝔼 i, f (X i)) - 𝔼 x, f x)^2 =
      (𝔼 i, 𝔼 j, u (X i) * u (X j)) := by
    simp only [← Finset.mul_expect,← Finset.expect_mul,u,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty,sq]
  simp_rw [hu]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect fun j _ ↦ hp i j).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp

variable (R rounds : ℕ) (D : Observer g n p)
local notation "η" => UniformInterval.sample q R rounds
local notation "Mat" => Masks q n (errorCount g n p)

noncomputable def trial (a : Fin m) (x y : Bits d) (A : Mat) :=
  let r := join e Bool (x,b)
  let t := join e Bool (y,b)
  let v := vecMul (binaryEmbed r) A
  Mask.smooth g p η D A (v + phase g p (T.table a t) r) - Mask.smooth g p η D A v

theorem trial_bound (a : Fin m) (x y : Bits d) (A : Mat) :
    |trial g p e T b R rounds D a x y A| ≤ 1 := by
  have hp (Y : ProbComp Bool) : (Pr[= true | Y]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simp only [trial,Mask.smooth,abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

theorem unbiased (a : Fin m) (x y : Bits d) :
    (𝔼 A, trial g p e T b R rounds D a x y A) = entry g p η D e T b a x y := by
  have ha (u v : Fin (errorCount g n p) → ZMod q) : -u + (v + u) = v := by abel
  simp only [entry,affine,response,average,ha,neg_add_cancel,add_zero,trial,
    Finset.expect_sub_distrib]


variable {l : ℕ}
local notation "Y" => trial g p e T b R rounds D
local notation "V" => entry g p η D e T b

noncomputable def energy (X : Fin N → Bits d) (A : Fin l → Mat) :=
  ∑ a : Fin m, ∑ i : Fin N, ∑ j : Fin N,
    ((𝔼 t, Y a (X i) (X j) (A t)) - V a (X i) (X j))^2

theorem expected_energy (X : Fin N → Bits d) (l : ℕ) [NeZero l] :
    (𝔼 A : Fin l → Mat, energy g p e T b R rounds D X A) ≤
      m * (N * (N * (4 / (l:ℝ)))) := by
  simp only [energy,Finset.expect_sum_comm]
  refine le_trans (b := ∑ _a : Fin m, ∑ _i : Fin N, ∑ _j : Fin N, 4 / (l:ℝ))
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (by simp)
  rw [← unbiased]
  exact variance _ (trial_bound g p e T b R rounds D a (X i) (X j)) l

open scoped Classical in
noncomputable def observed (X : Fin N → Bits d) (K : ℕ) (τ : ℝ) (A : Fin l → Mat) : ℝ :=
  if ∃ (s : ℝ) (f : Fin (K+1) ↪ Fin N), (s = 1 ∨ s = -1) ∧
    ∀ pick : Fin (K+1) → Fin (K+1) → Fin m,
      let H : Matrix (Fin (K+1)) (Fin (K+1)) ℝ :=
        Matrix.of fun i j ↦ 𝔼 t, Y (pick i j) (X (f i)) (X (f j)) (A t)
      (∀ i, τ/2 < s * H i i) ∧ H.det ≠ 0 then 1 else 0

theorem stable (X : Fin N → Bits d) (K : ℕ) {τ : ℝ} (ht : 0 < τ) (A : Fin l → Mat) :
    flag g p η D e T b X K τ ≤ observed g p e T b R rounds D X K τ A +
      energy g p e T b R rounds D X A / (τ / (2*((K:ℝ)+1)))^2 := by
  classical
  let δ := τ / (2*((K:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 ≤ energy g p e T b R rounds D X A := by unfold energy; positivity
  have ho : 0 ≤ observed g p e T b R rounds D X K τ A := by unfold observed; split <;> norm_num
  unfold flag
  split
  case isFalse => positivity
  next hw =>
    by_cases hu : δ^2 ≤ energy g p e T b R rounds D X A
    · exact (one_le_div (by positivity)).mpr hu |>.trans (le_add_of_nonneg_left ho)
    obtain ⟨s,f,hs,hf,hm⟩ := hw
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold observed
    apply le_of_eq
    symm
    apply ite_eq_left
    refine ⟨s,f,hs,fun pick ↦ ?_⟩
    intro H
    let G := Matrix.of (fun i j ↦ V (pick i j) (X (f i)) (X (f j)))
    have hclose (i j) : |(H-G) i j| ≤ δ := by
      let W := fun a i j ↦ ((𝔼 t, Y a (X i) (X j) (A t)) - V a (X i) (X j))^2
      have hw : ((H-G) i j)^2 ≤ energy g p e T b R rounds D X A := by
        change W (pick i j) (f i) (f j) ≤ ∑ a, ∑ i, ∑ j, W a i j
        exact (Finset.single_le_sum (f := W (pick i j) (f i)) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (f j))).trans ((Finset.single_le_sum
          (f := fun k ↦ ∑ u, W (pick i j) k u) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (f i))).trans (Finset.single_le_sum
          (f := fun a ↦ ∑ i, ∑ j, W a i j)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (pick i j))))
      nlinarith [sq_abs ((H-G) i j)]
    constructor
    · intro i
      have hδ : δ ≤ τ/2 := by
        unfold δ
        apply div_le_div_of_nonneg_left ht.le (by norm_num)
        linarith [(Nat.cast_nonneg (α := ℝ) K)]
      have hh := hclose i i
      simp only [Matrix.sub_apply,G,Matrix.of_apply,anchored] at hh
      rcases hs with rfl|rfl <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,hf i]
    have hv : (G + (H-G)).det ≠ 0 := hm pick (H-G) hclose
    simpa using hv


noncomputable def empirical (N K l : ℕ) (τ : ℝ) :=
  𝔼 c, 𝔼 X : Fin N → Bits d, 𝔼 A : Fin l → Mat, observed g p e T c R rounds D X K τ A

theorem transfer (N K l : ℕ) [NeZero l] {τ : ℝ} (ht : 0 < τ) :
    risk g p η D e T N K τ ≤ empirical g p e T R rounds D N K l τ +
      m * (N * (N * (4 / (l:ℝ)))) / (τ / (2*((K:ℝ)+1)))^2 := by
  have h {α : Type} [Fintype α] [Nonempty α] (a : ℝ) (f : α → ℝ) :
      (𝔼 i, f i) + a = 𝔼 i, (f i + a) := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [risk,empirical,h]
  refine Finset.expect_le_expect fun c _ ↦ ?_
  rw [h]
  refine Finset.expect_le_expect fun X _ ↦ ?_
  have hh := Finset.expect_le_expect (s := Finset.univ)
    (fun A _ ↦ stable g p e T c R rounds D X K ht (A : Fin l → Mat))
  rw [Fintype.expect_const,Finset.expect_add_distrib,← Finset.expect_div] at hh
  exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (expected_energy g p e T c R rounds D X l) (sq_nonneg _)))

end Empirical

def draws (m N K j k : ℕ) :=
  32 * (m+1) * (N+1)^2 * (K+1)^2 * ((k+1)^(j+1))^3

instance (m N K j k : ℕ) : NeZero (draws m N K j k) := ⟨by unfold draws; positivity⟩

theorem draws_bound (m N K j k : ℕ) :
    m * (N * (N * (4 / (draws m N K j k:ℝ)))) /
      (precision j k / (2*((K:ℝ)+1)))^2 ≤ precision j k / 2 := by
  simp only [draws,precision,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) N,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) N)]

theorem empirical_security (hl : Hard r) (hd : Small D P)
    (h : ∀ j : ℕ, ∃ (K U : Polynomial ℕ) (L : ∀ k, LayoutAt r k)
        (A : ∀ k, Menu (native k) (dimension k) (publicSamples k) (U.eval k)),
      ∀ᶠ k in Filter.atTop,
        let N := (sample j K).eval k
        empirical (native k) (publicSamples k) (L k) (A k) (wideRadius k) (retries k)
          (D k) N (K.eval k) (draws (U.eval k) N (K.eval k) j k) (precision j k)
          ≤ precision j k / 2) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply security D hl hd
  intro j
  obtain ⟨K,U,L,A,ha⟩ := h j
  refine ⟨K,U,L,A,?_⟩
  filter_upwards [ha] with k hk
  let N := (sample j K).eval k
  have ht : 0 < precision j k := by unfold precision; positivity
  refine (transfer _ _ _ _ _ _ _ N (K.eval k) (draws (U.eval k) N (K.eval k) j k) ht).trans ?_
  exact (add_le_add hk (draws_bound _ _ _ _ _)).trans (by rw [add_halves])

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.MarginSample
