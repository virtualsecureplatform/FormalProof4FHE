module
public import FormalProof4FHE.TFHE.PBSRenewStep
@[expose] public section
/-! Stock phase-level renewal with renewed and reused evaluation randomness. -/
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) (e : ℤ) (freshBoth : Bool)

def acc (v : Draw) := (drawSetup g s y v.1).acc (backend t (drawSetup g s y v.1))
  (g.center a b + e) (values (tape g freshBoth v.2)) positive stock.n

def output (v : Draw) : Word := extracted s.highKey (acc t g a b s y e freshBoth v)

def miss (v : Draw) := ¬ Within (output t g a b s y e freshBoth v).val (encodeWord (g.truth a b)) (1/44)

theorem step (hk : FitsKey joint s) (he : |(e:ℝ)/2^32| ≤ 1/21) :
    (experiment rows).real (Set.ofPred (miss t g a b s y e freshBoth)) ≤ 7/2^44 := by
  obtain ⟨h₁,h₀⟩ := Bool.and_eq_true _ _ |>.mp (joint_check g)
  by_cases h : ActiveKey s
  · have hb := mode_source t g a b s rows y e freshBoth he h₁ hk (fun _ => h)
      measurePreserving_snd.hasLaw (masks rows) (independent rows)
    simpa only [joint, Nat.cast_ofNat] using! hb
  have hz := inactive s h
  have hl : lowWeight s.key ≤ 0 := by have := high_split s; omega
  have hb := mode_source t g a b s rows y e freshBoth he (l := joint.zeroCase) (both := false)
    h₀ ⟨hl,hz.le⟩ (by simp) measurePreserving_snd.hasLaw (masks rows) (independent rows)
  simpa only [Limits.zeroCase, joint, Nat.cast_ofNat] using! hb

def residual (w : Word) (bit : Bool) := roundingError ((w.val:ℤ) - encodeWord bit) 32

theorem carry (w : Word) (bit : Bool)
    (h : Within w.val (encodeWord bit) (1/44)) :
    |(g.form.right:ℝ) * residual w bit / 2^32| ≤ 1/21 := by
  have hw := (within_iff w bit (show 8 < 44 by decide)).mp (by simpa using h)
  norm_num [distance] at hw
  have hr : |(residual w bit : ℝ)| ≤ 97612893 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hw
  have hg : |(g.form.right:ℝ)| ≤ 2 := by
    exact_mod_cast (show |g.form.right| ≤ 2 by cases g <;> decide)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2^32)]
  linarith [mul_le_mul hg hr (abs_nonneg _) (by norm_num)]

def feedback (u : Stored) : Gate.Mask stock :=
  ⟨fun i => (Native.extractCipher u (some (Native.front admissible i))).toNat,
   fun i => (Native.extractCipher u (some (Native.rear i))).toNat⟩

variable (f : Gate) (c : Bool)

/-- Only masks are taken from the auxiliary setup. Both stages use
the same secret. -/
def replaceMasks (z : Setup stock) : Setup stock :=
  {s with suffixMask := z.suffixMask, switchMask := z.switchMask}

variable (z : Setup stock)

def next (v : Draw) (w : Draw) :=
  miss t g c (f.truth a b) (replaceMasks s z) (feedback (acc t f a b s y 0 true v))
    (g.form.right * residual (output t f a b s y 0 true v) (f.truth a b)) false w

theorem next_bound (hk : FitsKey joint s) (v : Draw) (h : ¬ miss t f a b s y 0 true v) :
    (experiment rows).real (Set.ofPred (next t g a b s y f c z v)) ≤ 7/2^44 := by
  apply step _ _ _ _ _ _ _ _ _ (show FitsKey joint (replaceMasks s z) from ⟨hk.low,hk.high⟩)
  rw [Int.cast_mul]
  exact carry g _ _ (not_not.mp h)

/-- The product resamples the evaluation tables, masks and primitive errors.
The secret is fixed and the second call takes the first extracted mask and phase. -/
theorem consecutive (hk : FitsKey joint s) :
    ((experiment rows).prod (experiment rows)).real
      {v | miss t f a b s y 0 true v.1 ∨ next t g a b s y f c z v.1 v.2} ≤ 14/2^44 := by
  let A := miss t f a b s y 0 true
  let B := next t g a b s y f c z
  let μ := (experiment rows).prod (experiment rows)
  have h₁ : μ.real {v | A v.1} ≤ 7/2^44 := by
    have hf : HasLaw Prod.fst (experiment rows) μ := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := A) ((Set.to_countable _).measurableSet)]
    exact step t f a b s rows y 0 true hk (by norm_num)
  have h₂ : μ.real {v | ¬ A v.1 ∧ B v.1 v.2} ≤ 7/2^44 := by
    apply average
    · norm_num
    intro v
    by_cases hv : A v
    · simp [hv]; norm_num
    · simp only [hv, not_false_eq_true, true_and]
      exact next_bound t g a b s rows y f c z hk v hv
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨hn, bad.resolve_left hn⟩

/-- A common secret and independent evaluation tables. The auxiliary
Base contributes only the second switch masks and fresh suffix. -/
abbrev ChainDraw := Base × (RightMask × Base) × Draw × Draw

def chainLaw := (uniform Base).prod ((uniform (RightMask × Base)).prod
  ((experiment rows).prod (experiment rows)))

set_option synthInstance.maxSize 4096 in
instance chainProb : IsProbabilityMeasure (chainLaw rows) := by
  unfold chainLaw
  infer_instance

def failed (v : ChainDraw) : Prop :=
  miss t f a b (baseSetup v.1) (rightMask v.2.1.1) 0 true v.2.2.1 ∨
  next t g a b (baseSetup v.1) (rightMask v.2.1.1) f c (baseSetup v.2.1.2) v.2.2.1 v.2.2.2

/- One exceptional secret event pays for both stages. -/
set_option synthInstance.maxSize 4096 in
theorem sampled40 :
    (chainLaw rows).real (Set.ofPred (failed t g a b f c)) ≤ 1/2^40 := by
  have hk : (chainLaw rows).real {v | ¬ FitsKey joint (baseSetup v.1)} ≤ 1/2^44 := by
    have hf : HasLaw Prod.fst (uniform Base) (chainLaw rows) := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
      ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
    simp only [he]
    exact Exact.key_tail
  have hb : (chainLaw rows).real {v | FitsKey joint (baseSetup v.1) ∧
      failed t g a b f c v} ≤ 14/2^44 := by
    apply average
    · norm_num
    intro u
    by_cases h : FitsKey joint (baseSetup u)
    · simp only [h, true_and]
      apply average
      · norm_num
      intro r
      exact consecutive t g a b (baseSetup u) rows (rightMask r.1) f c (baseSetup r.2) h
    · norm_num [h]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hb).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,bad⟩

/-- Arbitrary reuse is sound for two predeclared calls, even when
the draws coincide. Feedback selected by a previous result is different. -/
theorem sharedFixed (hk : FitsKey joint s) (y' : Gate.Mask stock)
    (he : |(e:ℝ)/2^32| ≤ 1/21) :
    (experiment rows).real {v | miss t f a b s y 0 true v ∨
      miss t g c (f.truth a b) s y' e false v} ≤ 1/2^40 :=
  (measureReal_union_le _ _).trans ((add_le_add
    (step t f a b s rows y 0 true hk (by norm_num))
    (step t g c (f.truth a b) s rows y' e false hk he)).trans (by norm_num))

/-- A shared-key feedback contract. The conditional transfer requirement
compares the downstream event with its product-law counterpart and
allows an additive dependence penalty. Neither independence nor this
penalty is inferred from the first radius. -/
def downstream (v w : Draw) :=
  ¬ miss t f a b s y 0 true v ∧ next t g a b s y f c s v w

theorem sharedFeedback (hk : FitsKey joint s) (ρ : Measure (Draw × Draw))
    [IsProbabilityMeasure ρ] (first : HasLaw Prod.fst (experiment rows) ρ)
    (transfer : ρ.real {v | downstream t g a b s y f c v.1 v.2} ≤
      ((experiment rows).prod (experiment rows)).real
        {v | downstream t g a b s y f c v.1 v.2} + 9/2^44) :
    ρ.real {v | miss t f a b s y 0 true v.1 ∨ next t g a b s y f c s v.1 v.2} ≤ 2/2^40 := by
  have h₁ : ρ.real {v | miss t f a b s y 0 true v.1} ≤ 7/2^44 := by
    rw [first.measureReal_eq (p := miss t f a b s y 0 true) ((Set.to_countable _).measurableSet)]
    exact step t f a b s rows y 0 true hk (by norm_num)
  have h₂ : ((experiment rows).prod (experiment rows)).real
      {v | downstream t g a b s y f c v.1 v.2} ≤ 7/2^44 := by
    apply average
    · norm_num
    intro v
    by_cases hv : miss t f a b s y 0 true v
    · simp [downstream,hv]; norm_num
    · simp only [downstream,hv,not_false_eq_true,true_and]
      exact next_bound t g a b s rows y f c s hk v hv
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ (transfer.trans (add_le_add_left h₂ _))).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨hn, bad.resolve_left hn⟩

/-- Keep the new operand's independent prefix and error but reuse the
entire first evaluation key, including the bootstrapping masks. -/
def reuse (vw : Draw × Draw) : Draw × Draw :=
  (vw.1, splitMasks.symm ((splitMasks vw.2.1).1,(splitMasks vw.1.1).2),
    vw.1.2.1,vw.2.2.2)

theorem same_key (vw : Draw × Draw) :
    prepare t (withRing s (splitMasks (reuse vw).2.1).2) (reuse vw).2.2.1 =
    prepare t (withRing s (splitMasks vw.1.1).2) vw.1.2.1 := by
  simp only [reuse, Equiv.apply_symm_apply]

def reusedLaw := ((experiment rows).prod (experiment rows)).map reuse

theorem reused_first : HasLaw Prod.fst (experiment rows) (reusedLaw rows) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [reusedLaw, Measure.map_map measurable_fst (measurable_of_countable _)]
  exact measurePreserving_fst.map_eq

theorem reused_conditional (hk : FitsKey joint s)
    (transfer : (reusedLaw rows).real {v | downstream t g a b s y f c v.1 v.2} ≤
      ((experiment rows).prod (experiment rows)).real
        {v | downstream t g a b s y f c v.1 v.2} + 9/2^44) :
    (reusedLaw rows).real {v | miss t f a b s y 0 true v.1 ∨ next t g a b s y f c s v.1 v.2}
      ≤ 2/2^40 := by
  have : IsProbabilityMeasure (reusedLaw rows) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable reuse).aemeasurable).mpr inferInstance
  exact sharedFeedback t g a b s rows y f c hk _ (reused_first rows) transfer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
