import FormalProof4FHE.LWE.GSWOneCircularNativeMomentBase

/-! # Averaging over unread bits on the branches of an adaptive computation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
open Prediction
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

section

variable {n u t b : ℕ}
local notation "Fn" => Bits n → ℝ
open NativeCube (PullsBack)
open BooleanRestriction (spread spread_at Short bitValue)

/-- The positions left free at a leaf. -/
abbrev Free (n u : ℕ) := ↥(Finset.univ.powersetCard u : Finset (Finset (Fin n)))

theorem free_card : Fintype.card (Free n u) = n.choose u := by
  simp [Free]

theorem size_free (S : Free n u) : S.val.card = u :=
  (Finset.mem_powersetCard.mp S.property).2

noncomputable def positions (S : Free n u) : Fin u ↪ Fin n :=
  (S.val.equivFinOfCardEq (size_free S)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem positions_mem (S : Free n u) (j : Fin u) : positions S j ∈ S.val :=
  ((S.val.equivFinOfCardEq (size_free S)).symm j).property

noncomputable def vary (S : Free n u) (y : Bits n) (x : Bits u) :=
  Parity.combine y (spread (positions S) x)

theorem unchanged (S : Free n u) (y : Bits n) (x : Bits u)
    (i : Fin n) (hi : i ∉ S.val) : vary S y x i = y i := by
  have h : ¬ ∃ j, positions S j = i := by
    rintro ⟨j,rfl⟩
    exact hi (positions_mem _ _)
  simp [vary,Parity.combine,spread,h]

theorem lift_vary (G : Type) [AddCommGroup G] (S : Free n u) (y : Bits n) :
    PullsBack G (vary S y) := by
  have hs : NativeSlice.Systematic (spread (positions S)) :=
    fun i ↦ ⟨_,spread_at _ i⟩
  intro T
  obtain ⟨U,c,he⟩ := NativeSlice.systematic_lift G hs T
  refine ⟨NativeHybrid.negate y U,c - binarySubsetSum U y,fun x ↦ ?_⟩
  have h := NativeHybrid.subset_shift y (spread (positions S) x) U
  rw [he] at h
  rw [← add_sub_assoc]
  exact eq_sub_of_add_eq h

/-- A partition into subcubes with u free bits. The output and the free
set are constant on each part. No algorithm for finding the parts is needed. -/
def Leaves (u : ℕ) (J : Fn) :=
  ∃ L : Bits n → Free n u, ∀ s y, (∀ i ∉ (L s).val, y i = s i) →
    L y = L s ∧ J y = J s

theorem average_leaves {J : Fn} (h : Leaves u J) (F : Fn) :
    ∃ L : Bits n → Free n u, (𝔼 s, F s * J s) =
      𝔼 s, (𝔼 x : Bits u, F (vary (L s) s x)) * J s := by
  obtain ⟨L,hl⟩ := h
  refine ⟨L,?_⟩
  have he (x : Bits u) : (𝔼 s, F s * J s) = 𝔼 s, F (vary (L s) s x) * J s := by
    let p := fun s ↦ vary (L s) s x
    have hp (s) : L (p s) = L s ∧ J (p s) = J s := hl _ _ (unchanged _ _ _)
    have hi : Function.Involutive p := by
      intro s
      change vary (L (p s)) (p s) x = _
      rw [(hp s).1]
      funext i
      simp [p,vary,Parity.combine]
    symm
    apply Fintype.expect_equiv hi.toPerm
    intro s
    change _ = F (p s) * J (p s)
    rw [(hp s).2]
  simp only [Finset.expect_mul]
  rw [Finset.expect_comm]
  simp only [← he,Finset.expect_const Finset.univ_nonempty]

theorem path_sets {f : Bits n → Bool} (h : Short t f) :
    ∃ R : Bits n → Finset (Fin n), ∀ s, (R s).card < t ∧
      ∀ y, (∀ i ∈ R s, y i = s i) → R y = R s ∧ f y = f s := by
  induction h with
  | leaf => exact ⟨fun _ ↦ ∅,by simp⟩
  | @branch t i f g _ _ ih jh =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨U,hU⟩ := jh
    refine ⟨fun s ↦ insert i (if s i then R s else U s),fun s ↦ ?_⟩
    constructor
    · apply lt_of_le_of_lt (Finset.card_insert_le _ _)
      split
      · exact Nat.succ_lt_succ (hR s).1
      · exact Nat.succ_lt_succ (hU s).1
    intro y hy
    have he := hy i (Finset.mem_insert_self _ _)
    have hh := fun l hl ↦ hy l (Finset.mem_insert_of_mem hl)
    cases hs : s i
    · simp only [hs,Bool.false_eq_true,ite_false] at hh
      obtain ⟨hr,hf⟩ := (hU s).2 y hh
      simp [he,hs,hr,hf]
    · simp only [hs,ite_true] at hh
      obtain ⟨hr,hf⟩ := (hR s).2 y hh
      simp [he,hs,hr,hf]

theorem short_leaves {f : Bits n → Bool} (h : Short t f) (ht : t+u ≤ n+1) :
    Leaves u (bitValue ∘ f) := by
  obtain ⟨R,hR⟩ := path_sets h
  have hex (Z : {S : Finset (Fin n) // S.card < t}) :
      ∃ L : Free n u, L.val ⊆ Z.valᶜ := by
    have hz : u ≤ Z.valᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]
      have := Z.property
      omega
    obtain ⟨C,hc,he⟩ := Finset.exists_subset_card_eq hz
    exact ⟨⟨C,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩⟩,hc⟩
  choose E hE using hex
  refine ⟨fun s ↦ E ⟨R s,(hR s).1⟩,fun s y hy ↦ ?_⟩
  have hh : ∀ i ∈ R s, y i = s i := by
    intro i hi
    exact hy i fun he ↦ (Finset.mem_compl.mp (hE _ he)) hi
  obtain ⟨hr,hf⟩ := (hR s).2 y hh
  exact ⟨congrArg E (Subtype.ext hr),congrArg bitValue hf⟩

def Readable (u : ℕ) (J : Fn) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (g : I → Bits n → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i s, |g i s| ≤ 1) ∧
    (∀ i, Leaves u (g i)) ∧ (∀ s, J s = ∑ i, p i * g i s)

theorem choose_leaf {J : Fn} (h : Readable u J) (F : Fn) :
    ∃ g : Fn, (∀ s, |g s| ≤ 1) ∧ Leaves u g ∧
      |𝔼 s, F s * J s| ≤ |𝔼 s, F s * g s| := by
  obtain ⟨I,hI,p,g,hp,hs,hg,hl,he⟩ := h
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ |𝔼 s, F s * g i s|) hn
  refine ⟨g i,hg i,hl i,?_⟩
  simp only [he,Finset.mul_sum,mul_left_comm (F _) (p _),Finset.expect_sum_comm,
    ← Finset.mul_expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, p j * |𝔼 s, F s * g i s| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (hi j hj) (hp j)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem abs_power (x : ℝ) (a : ℕ) (ha : 0 < a) :
    |x| ^ (2^(2*a)) = x ^ (2^(2*a)) := by
  rw [← Nat.succ_pred_eq_of_pos (show 0 < 2*a by omega),pow_succ',pow_mul,pow_mul, sq_abs]

theorem leaf_bound (a : ℕ) (ha : 0 < a) {J : Fn} (h : Readable u J) (F : Fn) :
    (𝔼 s, F s * J s) ^ (2^(2*a)) ≤
      ∑ S : Free n u, 𝔼 s, (𝔼 x, F (vary S s x)) ^ (2^(2*a)) := by
  obtain ⟨g,hg,hl,hc⟩ := choose_leaf h F
  obtain ⟨L,he⟩ := average_leaves hl F
  rw [← abs_power _ a ha]
  refine (pow_le_pow_left₀ (abs_nonneg _) hc _).trans ?_
  rw [abs_power _ a ha,he,← Finset.expect_sum_comm]
  refine (NativeCube.mean_power _ _).trans (Finset.expect_le_expect (fun s _ ↦ ?_))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun S : Free n u ↦ (𝔼 x, F (vary S s x)) ^ (2^(2*a)))
    (fun i _ ↦ by rw [← abs_power _ a ha]; positivity) (Finset.mem_univ (L s)))
  rw [← abs_power _ a ha,← abs_power (𝔼 x, F (vary (L s) s x)) a ha,abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) (hg s)) _

end

/-! ## A comparison for adaptive choices of the free bits -/

section

variable {n u : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "Fn" => Bits n → ℝ
local notation "Scores" => (Fin n → G) → G → Bits n → ℝ
open NativeBias (deviation sampleAt integrate correlated independentMean deviation_bound)
open NativeCube (Representative deviation_balanced mean_power)

theorem adaptive (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hb : Balanced (2*a) f)
    (W : Fn) (hw : ∀ s, |W s| ≤ 1)
    (J : Scores) (h : ∀ T z, Readable u (J T z)) :
    (𝔼 T, 𝔼 z, 𝔼 s, sampleAt f T z s * W s * J T z s)^(2^(2*a)) ≤
      (n.choose u : ℝ) * (K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u) := by
  refine (mean_power _ _).trans (le_trans (Finset.expect_le_expect fun T _ ↦
    (mean_power _ _).trans (Finset.expect_le_expect fun z _ ↦
      leaf_bound a ha (h T z) (fun s ↦ sampleAt f T z s * W s))) ?_)
  simp only [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : Free n u, K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u := by
      apply Finset.sum_le_sum
      intro S _
      conv_lhs => arg 2; ext T; rw [Finset.expect_comm]
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
        restricted a ha hG (lift_vary G S s) f hf hb W hw
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,free_card,nsmul_eq_mul]

theorem integrate_sign (D : G → G) (J : Scores) :
    ∃ W : Fn, (∀ s, |W s| ≤ 1) ∧
      (𝔼 s, |correlated D J s - independentMean J s|) =
        K * (𝔼 T, 𝔼 z, 𝔼 s, sampleAt (deviation D) T z s * W s * J T z s) := by
  let W := fun s ↦ if correlated D J s - independentMean J s < 0 then (-1:ℝ) else 1
  refine ⟨W,fun s ↦ by unfold W; split <;> norm_num,?_⟩
  have he (T : Rows) (s : Bits n) :
      K * (𝔼 z, sampleAt (deviation D) T z s * W s * J T z s) =
      (𝔼 r, W s * J T (binarySubsetSum T s + D r) s) - 𝔼 z, W s * J T z s := by
    simp only [sampleAt,mul_assoc]
    exact integrate D _ (fun z ↦ W s * J T z s)
  conv_rhs =>
    rhs
    arg 2
    ext T
    rw [Finset.expect_comm]
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.mul_expect]
  simp only [he,Finset.expect_sub_distrib,← Finset.mul_expect,← mul_sub]
  change |correlated D J s - independentMean J s| =
    W s * (correlated D J s - independentMean J s)
  unfold W
  split
  next h => rw [abs_of_neg h,neg_one_mul]
  next h => rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem compare (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (D : G → G) (hD : Representative (2*a) D)
    (J : Scores) (h : ∀ T z, Readable u (J T z)) :
    (𝔼 s, |correlated D J s - independentMean J s|)^(2^(2*a)) ≤
      K^(2^(2*a)) * ((n.choose u : ℝ) * (K^(2^(2*a)-1) * (1/(2:ℝ)^a)^u)) := by
  obtain ⟨W,hw,he⟩ := integrate_sign D J
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (adaptive a ha hG _ (deviation_bound D) (deviation_balanced D hD) W hw J h) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
