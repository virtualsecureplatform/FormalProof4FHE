import FormalProof4FHE.LWE.GSWOneCircularStoredParitySidon

/-! # Wrong binary witnesses and the public marginal of an affine simulation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

section Generic
variable {q n m : ℕ} [NeZero q]
local notation "Mat" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Vec" => Fin m → ZMod q

omit [NeZero q] in
theorem onto (s t : Bits n) (hne : s ≠ t) (y : Vec) :
    ∃ U : Mat, vecMul (binaryEmbed s) U - vecMul (binaryEmbed t) U = y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨fun j ↦ if j = i then (if s i then y else -y) else 0,?_⟩
  funext j
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  all_goals simp [vecMul,dotProduct,ite_apply,mul_ite,binaryEmbed,hs,ht]

theorem uniform_difference (s t : Bits n) (hne : s ≠ t) (u : Vec) (F : Vec → ℝ) :
    (𝔼 A : Mat, F (vecMul (binaryEmbed s) A - vecMul (binaryEmbed t) A + u)) =
      𝔼 y, F y := by
  let d := fun A : Mat ↦ vecMul (binaryEmbed s) A - vecMul (binaryEmbed t) A + u
  have h (y : Vec) : (𝔼 A, F (d A + y)) = 𝔼 A, F (d A) := by
    obtain ⟨U,hU⟩ := onto s t hne y
    refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
    simp only [d,Equiv.coe_addRight,vecMul_add]
    rw [← hU]
    congr 1
    abel
  calc
    _ = 𝔼 y, 𝔼 A, F (d A + y) := by simp only [h,Finset.expect_const Finset.univ_nonempty]; rfl
    _ = _ := by
      rw [Finset.expect_comm]
      have he (A : Mat) : (𝔼 y, F (d A + y)) = 𝔼 y, F y :=
        Fintype.expect_equiv (Equiv.addLeft (d A)) _ _ fun _ ↦ rfl
      simp only [he,Finset.expect_const Finset.univ_nonempty]

variable (g : GSWGadget.Parameters q) (p E : ℕ)
local notation "M" => errorCount g n p
local notation "Masks" => Matrix (Fin n) (Fin (errorCount g n p)) (ZMod q)
local notation "Tape" => Fin (errorCount g n p) → ZMod q

noncomputable def other (s : Bits n) (X : BatchTranscript (ZMod q) n M) :=
  ∑ t : Bits n, if t ≠ s ∧ check g p E X t = true then (1:ℝ) else 0

theorem other_bound (s : Bits n) (u : Tape) :
    (𝔼 A : Masks, other g p E s (A,vecMul (binaryEmbed s) A + u)) ≤
      2^n * (2*(E:ℝ)+1)^M / (q:ℝ)^M := by
  unfold other
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : Bits n, (2*(E:ℝ)+1)^M / (q:ℝ)^M)
    (Finset.sum_le_sum fun t _ ↦ ?_) (by simp [Bits,mul_div_assoc])
  by_cases h : s = t
  · subst t
    simp
    positivity
  let F := fun y : Tape ↦ if check g p E (0,y) t = true then (1:ℝ) else 0
  have he (A : Masks) :
      (if t ≠ s ∧ check g p E (A,vecMul (binaryEmbed s) A + u) t = true then (1:ℝ) else 0) =
      F (vecMul (binaryEmbed s) A - vecMul (binaryEmbed t) A + u) := by
    simp only [F,ne_eq,Ne.symm h,not_false_eq_true,true_and,check,center,vecMul_zero,zero_add]
    have heq : vecMul (binaryEmbed s) A + u - (vecMul (binaryEmbed t) A + signal g p t) =
        vecMul (binaryEmbed s) A - vecMul (binaryEmbed t) A + u - signal g p t := by abel
    simp only [← Pi.sub_apply,heq]
  simp_rw [he]
  rw [uniform_difference s t h u F,Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (window g p E 0 t) (by positivity)

end Generic
theorem swap {X Y : Type} [Fintype X] [Fintype Y]
    (p : ProbComp X) (q : ProbComp Y) (F : X → Y → ℝ) :
    expectation p (fun x ↦ expectation q (F x)) =
      expectation q (fun y ↦ expectation p (fun x ↦ F x y)) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

noncomputable def wrong (k : ℕ) (y : Sample k) :=
  other (native k) (publicSamples k) (wideRadius k) y.1 y.2

theorem wrong_mean (k : ℕ) (hk : 2 ≤ k) (u : Secret k → Body k) :
    expectation (source k) (fun x ↦ wrong k (x.1,x.2 + (0,u x.1))) ≤ (1/2:ℝ)^k := by
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,wrong,Prod.mk_add_mk,
    add_zero,add_assoc]
  rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro s
  rw [swap _ _ (fun A e ↦ other (native k) (publicSamples k) (wideRadius k) s
    (A,vecMul (binaryEmbed s) A + (e + u s)))]
  rw [← expectation_const (ProbComp.sampleIID (count k) (fresh k)) ((1/2:ℝ)^k)]
  apply Span.mono_E
  intro e
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact (other_bound (native k) (publicSamples k) (wideRadius k) s (e + u s)).trans (margin k hk)

theorem correct_iff (k : ℕ) (y : Sample k) :
    check (native k) (publicSamples k) (wideRadius k) y.2 y.1 = true ↔ nativeValid k y := by
  rw [check,decide_eq_true_eq]
  unfold nativeValid valid actual center
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub,
    sub_right_comm]

def consistent (k : ℕ) (X : Batch k) : Prop :=
  ∃ t : Secret k, check (native k) (publicSamples k) (wideRadius k) X t = true

open scoped Classical

noncomputable def test (k : ℕ) (X : Batch k) : ℝ := if consistent k X then 1 else 0

theorem wrong_nonneg (k : ℕ) (y : Sample k) : 0 ≤ wrong k y := by
  unfold wrong other
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem paid (k : ℕ) (y : Sample k) (h : consistent k y.2) (hn : ¬ nativeValid k y) :
    1 ≤ wrong k y := by
  obtain ⟨t,ht⟩ := h
  have hd : t ≠ y.1 := by
    intro he
    subst t
    exact hn ((correct_iff k y).mp ht)
  unfold wrong other
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ t))
  · rw [ite_eq_left (And.intro hd ht)]
  · split <;> norm_num

theorem one_shift (k : ℕ) (hk : 4 ≤ k) (z : Batch k) :
    expectation (source k) (fun x ↦ test k (shiftedBy k x z).2) ≤ 2 * (1/2:ℝ)^k := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (small k hk z)
    (wrong_mean k (by omega) (fun s ↦ (applyShift k z s).2)))
  rw [← expectation_add]
  unfold expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    change test k (shiftedBy k x z).2 ≤ hit k z x + wrong k (shiftedBy k x z)
    unfold test hit
    split
    · rename_i ht
      by_cases hy : nativeValid k (shiftedBy k x z)
      · rw [ite_eq_left (necessary k x z (valid_source k x hx) hy)]
        exact le_add_of_nonneg_right (wrong_nonneg _ _)
      exact le_add_of_nonneg_of_le (by split <;> norm_num) (paid k _ ht hy)
    exact add_nonneg (by split <;> norm_num) (wrong_nonneg _ _)
  simp [probOutput_eq_zero_of_not_mem_support hx]

noncomputable def acceptance (k : ℕ) (K : Sample k → ProbComp (Batch k)) :=
  expectation (simulate k K) (fun y ↦ test k y.2)

theorem native_acceptance (k : ℕ) :
    expectation (target k) (fun y ↦ test k y.2) = 1 := by
  rw [target,expectation_map]
  conv_rhs => rw [← expectation_const (source k) 1]
  unfold expectation
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · have h : consistent k (x.2 + actual k x) := by
      refine ⟨x.1,(correct_iff k (x.1,x.2 + actual k x)).mpr ?_⟩
      unfold nativeValid
      rw [show actual k (x.1,x.2 + actual k x) = actual k x from rfl,add_sub_cancel_right]
      exact valid_source k x hx
    exact congrArg (fun t ↦ Pr[= x | source k].toReal * t) (ite_eq_left h)
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem public_limit (k : ℕ) (hk : 4 ≤ k) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :
    shared k K μ B + acceptance k K ≤ 1 + (B:ℝ) * (2 * (1/2:ℝ)^k) := by
  let F := fun x z ↦ test k (shiftedBy k x z).2
  have hu : expectation (source k) (fun x ↦ expectation μ (F x)) ≤ 2 * (1/2:ℝ)^k := by
    rw [swap,← expectation_const μ (2 * (1/2:ℝ)^k)]
    exact Span.mono_E _ (one_shift k hk)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg B)))
  have ha : acceptance k K = expectation (source k) (fun x ↦ expectation (K x) (F x)) := by
    simp only [acceptance,simulate,Span.bind_E,expectation_pure]
    rfl
  rw [ha,shared,← expectation_add,← expectation_const_mul]
  conv_rhs => lhs; rw [← expectation_const (source k) 1]
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  conv_rhs => lhs; rw [← expectation_const (K x) 1]
  unfold expectation
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  dsimp only [F,test]
  split
  · simp only [mul_one]
    rw [add_comm (min _ _)]
    exact add_le_add le_rfl (min_le_right _ _)
  · simp only [mul_one,mul_zero,add_zero]
    exact min_le_left _ _

open GSWMixedStoredView

def display (k : ℕ) (y : Sample k) : View k :=
  storeTranscript (native k) y.2

noncomputable def publicTest (k : ℕ) (v : View k) :=
  test k (readView (native k) (maskingView (native k) v))

theorem stored (k : ℕ) (S : ProbComp (Sample k)) :
    expectation (display k <$> S) (publicTest k) = expectation S (fun y ↦ test k y.2) := by
  rw [expectation_map]
  simp only [publicTest,display,readView_storeTranscript]

theorem operational (k : ℕ) :
    evalDist (real (native k) (dimension k) (publicSamples k) (fresh k)) =
      evalDist (display k <$> target k) := by
  rw [real_normalized]
  simp only [target,source,Pair.instanceDraw,map_eq_bind_pure_comp,Function.comp_def,
    fixedRealView,GSWBinaryRandomization.realView,bind_assoc,pure_bind,display,actual,
    signal,Prod.mk_add_mk,add_zero]
  simp_rw [add_right_comm (vecMul _ _) _ (GSWBinaryRandomization.signal _ _ _)]
  rfl

noncomputable def gap (k : ℕ) (K : Sample k → ProbComp (Batch k)) :=
  |expectation (real (native k) (dimension k) (publicSamples k) (fresh k)) (publicTest k) -
    expectation (display k <$> simulate k K) (publicTest k)|

theorem approximate (k : ℕ) (hk : 4 ≤ k) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :
    shared k K μ B ≤ gap k K + (B:ℝ) * (2 * (1/2:ℝ)^k) := by
  rw [gap,expectation_congr_evalDist (operational k),stored,stored,native_acceptance]
  change _ ≤ |1 - acceptance k K| + _
  linarith [public_limit k hk K μ B,le_abs_self (1 - acceptance k K)]

theorem exact_public (k : ℕ) (hk : 4 ≤ k) (K : Sample k → ProbComp (Batch k))
    (h : evalDist (real (native k) (dimension k) (publicSamples k) (fresh k)) =
      evalDist (display k <$> simulate k K))
    (μ : ProbComp (Batch k)) (B : ℕ) :
    shared k K μ B ≤ (B:ℝ) * (2 * (1/2:ℝ)^k) := by
  have h0 : gap k K = 0 := by rw [gap,expectation_congr_evalDist h,sub_self,abs_zero]
  simpa only [h0,zero_add] using approximate k hk K μ B

theorem uniqueness (k : ℕ) (hk : 2 ≤ k) :
    expectation (target k) (wrong k) ≤ (1/2:ℝ)^k := by
  rw [target,expectation_map]
  exact wrong_mean k hk (signal (native k) (publicSamples k))

def verify (k : ℕ) (f : Guess k) (v : View k) : Bool :=
  check (native k) (publicSamples k) (wideRadius k)
    (readView (native k) (maskingView (native k) v)) (f v)

noncomputable def verified (k : ℕ) (f : Guess k) :=
  expectation (real (native k) (dimension k) (publicSamples k) (fresh k))
    (fun v ↦ if verify k f v then (1:ℝ) else 0)

theorem validation (k : ℕ) (hk : 2 ≤ k) (F : ∀ k, Guess k) :
    wins k (F k) ≤ verified k (F k) ∧
    verified k (F k) ≤ wins k (F k) + (1/2:ℝ)^k := by
  let H : Sample k → ℝ := fun y ↦ if F k (display k y) = y.1 then 1 else 0
  have hh : wins k (F k) = expectation (target k) H := by
    rw [diagonal,target,expectation_map]
    rfl
  rw [hh,verified,expectation_congr_evalDist (operational k),expectation_map]
  simp only [verify,display,readView_storeTranscript]
  constructor
  · unfold expectation
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ support (target k)
    · have hv : nativeValid k y := by
        rw [target,support_map,Set.mem_image] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        unfold nativeValid
        rw [show actual k (x.1,x.2 + actual k x) = actual k x from rfl,add_sub_cancel_right]
        exact valid_source k x hx
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      simp only [H,display]
      by_cases ht : F k (storeTranscript (native k) y.2) = y.1
      · simp only [ht,ite_true,(correct_iff k y).mpr hv,le_refl]
      simp only [ht,ite_false]
      split <;> norm_num
    simp [probOutput_eq_zero_of_not_mem_support hy]
  refine le_trans ?_ (add_le_add le_rfl (uniqueness k hk))
  rw [← expectation_add]
  apply Span.mono_E
  intro y
  let t := F k (display k y)
  change (if check _ _ _ y.2 t then (1:ℝ) else 0) ≤
    (if t = y.1 then 1 else 0) + wrong k y
  split
  · rename_i ht
    by_cases he : t = y.1
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_right (wrong_nonneg k y)
    rw [ite_eq_right he,zero_add]
    unfold wrong other
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ t))
    · rw [ite_eq_left (And.intro he ht)]
    split <;> norm_num
  exact add_nonneg (by split <;> norm_num) (wrong_nonneg k y)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem circular_iff_verified (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k j, Builds (wires k) {fun x ↦ F k x j} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (verified k (F k))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro hw B F hf
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (hw B F hf)
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact ENNReal.ofReal_le_ofReal (validation k hk F).2
  intro hv B F hf
  refine negligible_of_eventuallyLE ?_ (hv B F hf)
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  exact ENNReal.ofReal_le_ofReal (validation k hk F).1

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public
