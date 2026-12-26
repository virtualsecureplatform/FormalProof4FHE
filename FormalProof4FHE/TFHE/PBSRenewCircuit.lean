module
public import FormalProof4FHE.TFHE.PBSRenewPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) (f : Gate) (c : Bool)

/-- Even a doubled second output fits the displacement budget of
`Renew.step`. A new application of that theorem needs fresh evaluation
randomness, since this arithmetic alone gives no independence. -/
theorem carry42 (w : Word) (bit : Bool)
    (h : Within w.val (encodeWord bit) (1/42)) :
    |(g.form.right:ℝ) * residual w bit / 2^32| ≤ 1/21 := by
  have hw := (within_iff w bit (show 8 < 42 by decide)).mp (by simpa using h)
  norm_num [distance] at hw
  have hr : |(residual w bit : ℝ)| ≤ 102261126 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hw
  have hg : |(g.form.right:ℝ)| ≤ 2 := by
    exact_mod_cast (show |g.form.right| ≤ 2 by cases g <;> decide)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2^32)]
  linarith [mul_le_mul hg hr (abs_nonneg _) (by norm_num)]

/-- A single prepared key for both evaluations. Only the three input
encryptions get fresh masks and noise. -/
def violation (u : Joint) : Prop :=
  let v := u.2.1
  let ek := prepare t (withRing s (splitMasks v.1).2) v.2.1
  let ct := evaluate t f ek
    (encrypt s (leftMask s (splitMasks v.1).1) a v.2.2.1)
    (encrypt s y b v.2.2.2)
  let out := evaluate t g ek (encrypt s (rightMask (u.2.2.1,u.1)) c u.2.2.2.1) ct
  outside44 (readPhase s ct) (f.truth a b) ∨
    outsideAt Wide.lim (readPhase s out) (g.truth c (f.truth a b))

theorem same (u : Joint) (ct : Cipher) :
    second t g c (setupRear s u.1) (inject u.2.1 u.2.2.1 u.2.2.2) ct =
    evaluate t g (prepare t (withRing s (splitMasks u.2.1.1).2) u.2.1.2.1)
      (encrypt s (rightMask (u.2.2.1,u.1)) c u.2.2.2.1) ct := by
  simp only [second,inject,Equiv.apply_symm_apply]
  rfl

theorem iff_bad (u : Joint) :
    violation t g a b s y f c u ↔ badPair t g a b s y f c u := by
  let v := u.2.1
  let ct := run t f a b s y v.1 v.2
  change outside44 (readPhase s ct) _ ∨ outsideAt _ (readPhase s
    (evaluate t g (prepare t (withRing s (splitMasks v.1).2) v.2.1)
      (encrypt s (rightMask (u.2.2.1,u.1)) c u.2.2.2.1) ct)) _ ↔ _
  rw [← same t g s c u]
  unfold ct
  rw [first_eq,second_eq t g c (f.truth a b),read_extract,read_extract,outside_eq,
    outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)]
  simp only [Wide.lim,Nat.cast_ofNat]
  rfl

abbrev TrialDraw := Base × RightMask × Joint
def circuitLaw : Measure TrialDraw := (uniform Base).prod ((uniform RightMask).prod (law rows))
instance circuitProb : IsProbabilityMeasure (circuitLaw rows) := by unfold circuitLaw; infer_instance
def circuitBad (w : TrialDraw) :=
  violation t g a b (baseSetup w.1) (rightMask w.2.1) f c w.2.2

/-- The same budget covers the sampled secret and both decoded bits and radii. -/
theorem circuit40 (hg : g.form.right = g.form.left) :
    (circuitLaw rows).real (Set.ofPred (circuitBad t g a b f c)) ≤ 1/2^40 := by
  have hk : (circuitLaw rows).real {v | ¬ FitsKey joint (baseSetup v.1)} ≤ 1/2^44 := by
    have hf : HasLaw Prod.fst (uniform Base) (circuitLaw rows) := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
      ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
    simp only [he]
    exact Exact.key_tail
  have hb : (circuitLaw rows).real {v | FitsKey joint (baseSetup v.1) ∧
      circuitBad t g a b f c v} ≤ 15/2^44 := by
    apply average
    · norm_num
    intro u
    by_cases h : FitsKey joint (baseSetup u)
    · simp only [h, true_and]
      apply average
      · norm_num
      intro r
      simp only [circuitBad,iff_bad]
      exact pair t g a b (baseSetup u) rows (rightMask r) f c h hg
    · norm_num [h]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hb).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,bad⟩
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
