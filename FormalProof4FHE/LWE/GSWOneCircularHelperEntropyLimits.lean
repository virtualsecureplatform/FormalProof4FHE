import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyTransfer
import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyTable

/-! # A common benchmark for two tests of the same batch -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open BoundedMoment

section

open Amplify (swapE pure_flag)
variable {n d r m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "R" => ZMod q
local notation "V" => ZMod v
local notation "Table" => BatchTranscript R n m
local notation "Outcome" => Bits n → Table → Bool
noncomputable def points (F K : Outcome) (s : Bits n) (X : Table) :=
  flag (F s X = true) + 4 * flag (K s X = true)

def JointBound (v d : ℕ) [NeZero v] (F K : Outcome) (p : ℝ) : Prop :=
  ∀ g : Matrix (Fin n) (Fin d) (ZMod v) → (Fin d → ZMod v) → Table,
    (𝔼 C, 𝔼 s : Bits n, points F K s (g C (binaryEmbed s ᵥ* C))) ≤ p

omit [NeZero q] in
theorem points_bound (F K : Outcome) (s : Bits n) (X : Table) : |points F K s X| ≤ 5 := by
  unfold points flag
  split_ifs <;> norm_num

theorem benchmark_bound (hq : q = u*v) (r : ℕ) (χ : ProbComp R) (η : ProbComp V)
    {F K : Outcome} {p : ℝ} (hp : JointBound v d F K p) :
    benchmark hq d r χ η F + 4 * benchmark hq d r χ η K ≤ p := by
  have hm {α : Type} [Fintype α] (P : ProbComp α) {f : α → ℝ}
      (hf : ∀ x, f x ≤ p) : expectation P f ≤ p :=
    (Span.mono_E P hf).trans_eq (expectation_const P p)
  simp only [benchmark,Finset.mul_expect,← Finset.expect_add_distrib,
    ideal,PartialSearch.event,pure_flag,← expectation_const_mul,← expectation_add]
  refine Finset.expect_le Finset.univ_nonempty fun c _ ↦
    Finset.expect_le Finset.univ_nonempty fun h _ ↦ hm _ fun H ↦ ?_
  rw [swapE]
  apply hm
  intro E
  conv_lhs =>
    arg 2
    ext C
    rw [swapE]
  rw [swapE]
  apply hm
  intro e
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact hp (fun C z ↦ (expand q c h (C * H + E),compressed hq h H z + e))

open Mini.Remix
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem joint_transfer (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (F K : Test i) (p : ℝ), Fits i F (J.eval i) → Fits i K (J.eval i) →
        JointBound (modulus (atRoot i)) (dimension (atRoot i)) F K p →
        score (fresh i) F + 4 * score (fresh i) K ≤ p + ε i := by
  obtain ⟨δ,hδ,hd⟩ := compare_model hl J
  have hε : negligible (fun i ↦ ENNReal.ofReal (5 * δ i)) := by
    simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using scaled 5 hδ
  refine ⟨_,hε,?_⟩
  filter_upwards [hd,smaller] with i hi hk
  intro F K p hf hg hp
  have hb : model i hk F + 4 * model i hk K ≤ p :=
    benchmark_bound (modulus_split i hk) _ _ _ hp
  linarith only [hb,hi hk F hf,hi hk K hg]

end

/-! ## Selective trials on the four openings -/

section

open Mini Mini.Remix Mini.Remix.Roll Mini.Remix.Roll.Wet
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual
open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable {k l : ℕ}
local notation "r" => sideDim l
local notation "n" => dimension l
local notation "Side" => Option (Fin (sideDim l))
variable (h : LayoutFit k l (publicSamples k)) (i : {j : Edge k // live k l j}) (f : Trial k l)
def selected (f : Trial k l) : Test l := fun _ ↦ f.accept

noncomputable def correct (h : LayoutFit k l (publicSamples k)) (i : {j : Edge k // live k l j}) (f : Trial k l) : Test l :=
  fun s X ↦ Bool.not (f.accept X && Interpolation.probe k h i s f.answer X)

theorem correct_flag (s : Bits n) (X : Observation l) :
    flag (correct h i f s X = true) = 1 - flag (loss k h i.val f s False X) := by
  cases ha : f.accept X <;> by_cases he : Roll.accurate k h i.val s (f.answer X) <;>
    simp [flag,correct,Interpolation.probe,loss,Wet.bad,he,ha]

theorem corners (hk : 1 ≤ k) (L : Layout k i) (X Y : Bool → Side → Bool)
    (hx : ∀ a, X a none = a) (hy : ∀ b, Y b none = b) (Z : Observation l) :
    (𝔼 a, 𝔼 b, points (selected f) (correct h i f) (Rectangle.join L (X a,Y b)) Z) ≤ 4 := by
  simp only [points,correct_flag,selected]
  by_cases ha : f.accept Z = true
  · let W := fun a b ↦ loss k h i.val f (Rectangle.join L (X a,Y b)) False Z
    have hw : ∃ a b, W a b := by
      by_contra! ht
      apply impossible h L hk (fun a ↦ (X a,0)) (fun b ↦ (Y b,0)) hx hy (f.answer Z)
      intro a b
      simpa only [key,W,loss,ha,↓reduceIte,Wet.bad,not_not] using ht a b
    obtain ⟨a,b,hw⟩ := hw
    have hn (a b) : 0 ≤ flag (W a b) := by unfold flag; split <;> norm_num
    have hv : flag (W a b) = 1 := by simp [flag,hw]
    change (𝔼 a, 𝔼 b, (flag (f.accept Z = true) + 4 * (1 - flag (W a b)))) ≤ 4
    rw [show flag (f.accept Z = true) = 1 by simp [flag,ha]]
    simp only [average_bool]
    cases a <;> cases b <;>
      linarith only [hv,hn true true,hn false true,hn true false,hn false false]
  simp [loss,ha,flag]

theorem trial_joint (hk : 1 ≤ k) (v d : ℕ) [NeZero v] :
    JointBound v d (selected f) (correct h i f) (4 + 2 * bitLoss r (v^d)) := by
  obtain ⟨L⟩ := layout k i
  intro g
  exact average_le L _ (points_bound _ _) g 4 (corners h i f hk L)

noncomputable def acceptance (f : Trial k l) :=
  𝔼 s, rate nativeFlood s (fun X ↦ f.accept X = true)

theorem selected_score : score (fresh l) (selected f) = acceptance f := by
  rw [score_eq,Finset.expect_comm]
  rfl

theorem correct_score :
    score (fresh l) (correct h i f) = 1 - Public.mistake k nativeFlood h i.val f := by
  rw [score_eq,Finset.expect_comm]
  simp only [correct_flag,SquaredBias.expectation_sub,expectation_const,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rfl

open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

noncomputable def trialCost (J : Polynomial ℕ) :=
  let w := 2 * (Polynomial.X + 1 : Polynomial ℕ)
  J + Interpolation.testCost size (w+w) J + 1

theorem trial_gates (hk : 1 ≤ k) {J : Polynomial ℕ} (hf : Cheap k f (J.eval k)) :
    Fits l (selected f) ((trialCost J).eval k) ∧
    Fits l (correct h i f) ((trialCost J).eval k) := by
  constructor
  · intro s
    refine hf.1.budget ?_
    simp only [trialCost,Polynomial.eval_add,Polynomial.eval_one]
    omega
  intro s
  have hn := h.cols
  apply (combine hf.1 (probe_gate k hk h i s hf.2) (fun a b ↦ !(a && b))).budget
  rw [Worst.Disclosure.Selective.Counts.high_width k hk]
  simp only [trialCost,Interpolation.testCost,phaseCost,Cell.diffCost,Public.Slope.Gates.addPrice,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,scale]
  gcongr

end

/-! ## A bound on selective accuracy from native binary LWE -/

section

open Mini Mini.Remix Mini.Remix.Roll Mini.Remix.Roll.Wet
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle
open Mini.Remix.Roll.Wet.Public
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
variable {k l : ℕ}
noncomputable def couplingLoss (j : ℕ) :=
  2 * bitLoss (sideDim j) (modulus (atRoot j)^dimension (atRoot j))

theorem coupling_small : negligible (fun i ↦ ENNReal.ofReal (couplingLoss i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled 10 DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [half_space] with i hi
  have hb : (modulus (atRoot i) ^ dimension (atRoot i):ℕ) * 2^(2*i) ≤ 2^sideDim i := by
    rw [show modulus (atRoot i) = 2^width (atRoot i) by unfold modulus; rfl,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold sideDim scale
    omega
  have he : ((modulus (atRoot i) ^ dimension (atRoot i):ℕ):ℝ) * (2:ℝ)^(2*i) ≤ 2^sideDim i := by
    exact_mod_cast hb
  apply ENNReal.ofReal_le_ofReal
  simp only [couplingLoss,bitLoss,Polynomial.eval_ofNat,Nat.cast_ofNat]
  have hs : Real.sqrt (((modulus (atRoot i) ^ dimension (atRoot i):ℕ):ℝ) / 2^sideDim i)
      ≤ (1/2:ℝ)^i := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,mul_comm i 2,div_pow,one_pow,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact he
  linarith only [hs]

/-- The trial may abstain as a function of its input. Its unconditional
probability of an accepted error is at least one quarter of the probability
of accepting, up to a negligible additive term uniform over the trial. -/
theorem selective (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (f : Trial t (atRoot t)),
        Cheap t f (J.eval t) →
          acceptance f ≤ 4 * mistake t nativeFlood h i.val f + ε t := by
  obtain ⟨δ,hδ,hd⟩ := joint_transfer hl ((trialCost J).comp (Polynomial.X^2))
  refine ⟨_,Remix.index_negligible (negligible_ofReal_add coupling_small hδ),?_⟩
  filter_upwards [grows.eventually hd,eventually_ge_atTop 1] with t ht hk
  intro h i f hf
  obtain ⟨hf₁,hf₂⟩ := trial_gates h i f hk hf
  have he : (trialCost J).eval t ≤ ((trialCost J).comp (Polynomial.X^2)).eval (atRoot t) := by
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact poly_mono _ (by have := square_bound t; omega)
  have hu := ht (selected f) (correct h i f) _ (fun s ↦ (hf₁ s).budget he)
    (fun s ↦ (hf₂ s).budget he) (trial_joint h i f hk _ _)
  rw [selected_score,correct_score] at hu
  unfold couplingLoss
  linarith only [hu]

theorem from_uniform (h : LayoutFit k l (publicSamples k)) {f : Trial k l} {b : ℕ}
    (hf : Cheap k f b) {δ : ℝ} (hb : Public.Bound l (addCost.eval k+b) δ) :
    uniformRate f.accept ≤ acceptance f + (δ + fee nativeFlood l) := by
  have ha (u : Fin (count l) → ZMod (modulus l)) :
      uniformRate f.accept - δ ≤ 𝔼 s, fixedRate (f.accept ∘ shift u) s := by
    have ht := hb _ (compiled (translate k h u hf.1)
      ((Builds.constant _ true).budget (Nat.zero_le _)))
    rw [← cross_cost,uniform_shift] at ht
    have hc (s : Affine.Secret l) : fixedRate (fun _ ↦ true) s = 1 := unitScore _
    have hu : uniformRate (l := l) (fun _ ↦ true) = 1 := unitScore _
    simp only [hc,hu,mul_one] at ht
    linarith only [(abs_le.mp ht).1]
  have hm := Span.mono_E (ProbComp.sampleIID (count l) (nativeFlood.sample l)) ha
  rw [expectation_const,HelperEntropy.exchange] at hm
  have hn := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦ noisy nativeFlood f.accept s
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hn
  unfold acceptance
  linarith only [hm,hn]

/-- Both quantities are the ones used in the sufficient condition
`Public.dense`. The left side is evaluated on an independent uniform
batch, while the right side uses matching fresh LWE observations. -/
theorem selective_uniform (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (f : Trial t (atRoot t)),
        Cheap t f (J.eval t) →
          uniformRate f.accept ≤ 4 * mistake t nativeFlood h i.val f + ε t := by
  obtain ⟨ε,hε,he⟩ := selective hl J
  obtain ⟨δ,hδ,hd⟩ := Public.envelope hl J
  refine ⟨_,negligible_ofReal_add hε
    (negligible_ofReal_add hδ (Remix.index_negligible (small_fee nativeFlood))),?_⟩
  filter_upwards [he] with t ht
  intro h i f hf
  linarith only [from_uniform h hf (hd t).2,ht h i f hf]

end

/-! ## Consequences for the fresh helper criteria -/

section

open Mini Mini.Remix Mini.Remix.Roll Mini.Remix.Roll.Wet
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle
open Mini.Remix.Roll.Wet.Public
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)
variable {k l : ℕ}
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation
open Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual
theorem quota_le (l : ℕ) : quota l ≤ (1:ℝ)/8 := by
  have hp : (1:ℝ) ≤ (dimension l:ℝ) := by
    exact_mod_cast (show 1 ≤ dimension l by rw [side_size]; omega)
  rw [quota,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

def firstPair (k l : ℕ) : {j : Edge k // live k l j} :=
  have hk : 1 < dimension k := by rw [side_size]; omega
  have hl : 1 < dimension l := by rw [side_size]; omega
  ⟨⟨(⟨0,by omega⟩,⟨1,hk⟩),by exact Nat.zero_lt_one⟩,hl⟩

theorem excludes_density (hl : Hard dimension) (A J : Polynomial ℕ) :
    ∀ᶠ t in atTop, ∀ h : LayoutFit t (atRoot t) (publicSamples t),
      ¬ Public.dense t nativeFlood h J (A.eval t) := by
  obtain ⟨ε,hε,he⟩ := selective_uniform hl J
  filter_upwards [he,eventually_small (scaled (2*A) hε)] with t ht hs
  intro h hh
  let i := firstPair t (atRoot t)
  obtain ⟨f,hf,ha,hm⟩ := hh i.val i.property
  have hn : 0 ≤ uniformRate f.accept := ENNReal.toReal_nonneg
  have hb : uniformRate f.accept ≤ 2 * ε t := by
    linarith only [ht h i f hf,hm,mul_le_mul_of_nonneg_left (quota_le (atRoot t)) hn,hn]
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hs
  linarith only [ha,hs,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (A.eval t))]

theorem excludes_interpolation (hl : Hard dimension) (J : Polynomial ℕ) :
    ∀ᶠ t in atTop, ∀ h : LayoutFit t (atRoot t) (publicSamples t),
      ¬ Interpolation.interpolates t nativeFlood h (J.eval t) := by
  obtain ⟨ε,hε,he⟩ := selective_uniform hl J
  obtain ⟨δ,_,hδ,hd⟩ := Motion.equivalent nativeFlood hl J
  have hv := eventually_small (scaled 2 (negligible_ofReal_add hε (scaled 4 hδ)))
  filter_upwards [he,hd,hv] with t ht hd' hs
  rintro h ⟨i,F,hf,ha⟩
  have hu := ht h i _ (Interpolation.cheap t hf)
  rw [show uniformRate (always t F).accept = 1 from unitScore _] at hu
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at hs
  linarith only [hu,(abs_le.mp (hd' h i F hf)).2,ha,hs,quota_le (atRoot t)]

theorem retry_bound (h : LayoutFit k l (publicSamples k)) (j : Edge k) (f : Trial k l)
    (p e : ℝ) (he : acceptance f ≤ 4*mistake k nativeFlood h j f + e) :
    p ≤ 4 * (𝔼 s, Wet.charge k nativeFlood h j f p s) + e := by
  have heq (s : Affine.Secret l) (X : Batch l) : flag (loss k h j f s True X) =
      flag (loss k h j f s False X) + (1 - flag (f.accept X = true)) := by
    cases hx : f.accept X <;> simp [loss,hx,flag]
  have hr (s : Affine.Secret l) : rate nativeFlood s (loss k h j f s True) =
      rate nativeFlood s (loss k h j f s False) + (1 - rate nativeFlood s (fun X ↦ f.accept X = true)) := by
    simp only [Wet.rate,heq,expectation_add,SquaredBias.expectation_sub,expectation_const,
      Finset.expect_add_distrib,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Wet.independent k nativeFlood h j f p s True
  have hf : mistake k nativeFlood h j f ≤ 𝔼 s, Wet.charge k nativeFlood h j f p s :=
    Finset.expect_le_expect (fun _ _ ↦ le_max_left _ _)
  rw [show flag True = 1 by simp [flag]] at ht
  simp only [hr,mul_one,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty] at ht
  unfold acceptance mistake at he
  unfold mistake at hf
  linarith only [he,ht,hf]

theorem excludes_retries (hl : Hard dimension) (A J : Polynomial ℕ) :
    ∀ᶠ t in atTop, ∀ h : LayoutFit t (atRoot t) (publicSamples t),
      ¬ Wet.localTrials t nativeFlood h J (A.eval t) := by
  obtain ⟨ε,hε,he⟩ := selective hl J
  filter_upwards [he,eventually_small (scaled (2*A) hε)] with t ht hs
  intro h hh
  let i := firstPair t (atRoot t)
  obtain ⟨f,p,hf,hp,_,ha,hm⟩ := hh i.val i.property
  have hb : p ≤ 2 * ε t := by
    linarith only [retry_bound h i.val f p _ (ht h i f hf),hm,
      mul_le_mul_of_nonneg_left (quota_le (atRoot t)) hp]
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hs
  linarith only [ha,hs,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (A.eval t))]

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
