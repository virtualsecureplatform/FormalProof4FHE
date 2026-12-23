module

public import FormalProof4FHE.TFHE.PBSMaskProjection
public import FormalProof4FHE.TFHE.PBSPrimitiveLaw

@[expose] public section

/-! Stock TFHEpp Boolean programmable bootstrapping at 2⁻⁴⁰.

Only primitive mask and error-word laws are supplied. No condition on
the switched mask, the rounding errors, or their correlations enters the
correctness theorem. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

variable (t : Twiddles) (s : Setup stock)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {center : ℤ} {lut : LUT} {bit : Bool}

/-- Ring masks do not enter the low switch. -/
theorem mask_pass (a : Prefix) (R : RingTape) :
    maskPass (withRing (withPrefix s a) R) = maskPass (withPrefix s a) := rfl

omit [IsProbabilityMeasure μ] in
theorem mask_probability (m : MaskSource μ) :
    μ.real {ω | maskPass (instantiate s (m.draw ω)) ≠ true} ≤ 1 / 2^41 := by
  have h := m.joint.measureReal_eq (p := fun a => maskPass (instantiate s a) ≠ true)
    ((Set.to_countable _).measurableSet)
  rw [h, uniform_mean, mask_mean s (fun u => flag (maskPass u ≠ true))]
  simpa only [mask_pass, Fintype.expect_const] using prefix_tail s

theorem rotation_probability (v : InputLaw stock) (rows : RowLaws stock)
    (src : WordSource μ v.measure rows) (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ)
    (center : ℤ) (lut : LUT) :
    μ.real {ω | 1/10 ≤ |∑ i, ∑ j,
      (path (backend t) (bounded t) center lut (instantiate s (m.draw ω))
        (values (src.draw ω))).term (i,j)|} ≤ 1 / 2^42 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    1/10 ≤ |∑ i, ∑ j, (path (backend t) (bounded t) center lut u (values x)).term (i,j)|
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun a x => event (instantiate s a) x) (by norm_num) ?_
  intro x
  rw [mask_mean s (fun u => flag (event u x))]
  exact Finset.expect_le Finset.univ_nonempty fun a _ =>
    projection_tail t (withPrefix s a) center (values x) lut

/-- A single stock 7×2, 3×6 subset PBS. Fix any admissible secret,
suffix masks and switching table. Supply a fresh independent prefix and
bootstrapping-key masks, and independent input and row error words with
their certified primitive laws. The lookup may be any checked window. -/
theorem primitive40 (v : InputLaw stock) (rows : RowLaws stock)
    (src : WordSource μ v.measure rows) (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ)
    (hw : checkWindow lut center bit = true) :
    μ.real {ω | Native.execute (t.library stock) (instantiate s (m.draw ω)) center
      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 := by
  simp only [Projected.execute]
  exact random_of_bounds accepted admissible v rows src m.draw m.joint.aemeasurable hi
    (instantiate s) (backend t) (bounded t) ((checkWindow_iff _ _ _).mp hw)
    (mask_probability s m) (rotation_probability t s v rows src m hi center lut)

section Product

/- The explicit experiment witnesses the source hypotheses. The first
coordinate contains the fresh masks, the second contains exactly the
words consumed by the input and the two evaluation keys. -/

abbrev Draw := Masks × WordTape stock

variable (v : InputLaw stock) (rows : RowLaws stock)

theorem word_prob (k : Slot stock) : IsProbabilityMeasure (wordLaw v.measure rows k) :=
  (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance

attribute [local instance] word_prob

def experiment : Measure Draw := (uniform Masks).prod (Measure.pi (wordLaw v.measure rows))

instance experiment_prob : IsProbabilityMeasure (experiment v rows) := by
  unfold experiment
  infer_instance

theorem coords {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : α → (i : ι) → β i} {ρ : (i : ι) → Measure (β i)}
    [∀ i, IsProbabilityMeasure (ρ i)] (h : HasLaw f (Measure.pi ρ) ν) :
    (∀ i, HasLaw (fun x => f x i) (ρ i) ν) ∧ iIndepFun (fun i x => f x i) ν := by
  have he (i : ι) : HasLaw (fun x => f x i) (ρ i) ν :=
    (measurePreserving_eval ρ i).hasLaw.comp h
  refine ⟨he, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).aemeasurable)).mpr ?_⟩
  rw [h.map_eq]
  exact congrArg Measure.pi (funext fun i => (he i).map_eq.symm)

def masks : MaskSource (experiment v rows) := by
  have hm : HasLaw Prod.fst (Measure.pi (fun _ : MaskSlot => uniform Word)) (experiment v rows) :=
    by rw [uniform_pi]; exact measurePreserving_fst.hasLaw
  exact ⟨Prod.fst, (coords hm).1, (coords hm).2⟩

def errors : WordSource (experiment v rows) v.measure rows := by
  have he : HasLaw Prod.snd (Measure.pi (wordLaw v.measure rows)) (experiment v rows) :=
    measurePreserving_snd.hasLaw
  exact ⟨Prod.snd, (coords he).1, (coords he).2⟩

theorem independent :
    IndepFun (masks v rows).draw (errors v rows).draw (experiment v rows) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (masks v rows).joint.aemeasurable
    (errors v rows).joint.aemeasurable).mpr
  change Measure.map id (experiment v rows) = _
  rw [Measure.map_id, (masks v rows).joint.map_eq, (errors v rows).joint.map_eq, toWords_law]
  rfl

/-- Explicit product measure for any certified primitive error laws.
The setup fields for the fresh prefix and ring masks are overwritten. -/
theorem product40 (hw : checkWindow lut center bit = true) :
    (experiment v rows).real {d | Native.execute (t.library stock) (instantiate s d.1) center
      (values d.2) lut ≠ bit} ≤ 1 / 2^40 :=
  primitive40 t s v rows (errors v rows) (masks v rows) (independent v rows) hw

/-- A concrete choice of primitive laws, with quantization and wraparound.
Gaussianity is used only for individual draws before conversion to words. -/
def idealExperiment := experiment (fresh (.normal stock)) (.normal stock)

theorem ideal40 (hw : checkWindow lut center bit = true) :
    idealExperiment.real {d | Native.execute (t.library stock) (instantiate s d.1) center
      (values d.2) lut ≠ bit} ≤ 1 / 2^40 :=
  product40 t s (fresh (.normal stock)) (.normal stock) hw

/-- In particular, the standard Boolean refresh needs no window input. -/
theorem refresh40 (b : Bool) :
    idealExperiment.real {d | Native.execute (t.library stock) (instantiate s d.1) (encodeWord b)
      (values d.2) positive ≠ b} ≤ 1 / 2^40 :=
  ideal40 t s ((checkWindow_iff _ _ _).mpr (refreshWindow b))

/-- Average over independently chosen secrets and remaining masks. The
distribution of that setup may be arbitrary and internally correlated. -/
theorem mixture40 {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (base : A → Setup stock)
    (hw : checkWindow lut center bit = true) :
    (ρ.prod (experiment v rows)).real {u | Native.execute (t.library stock)
      (instantiate (base u.1) u.2.1) center (values u.2.2) lut ≠ bit} ≤ 1 / 2^40 := by
  rw [measureReal_def, Measure.prod_apply ((Set.to_countable _).measurableSet)]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  refine le_trans (b := ∫⁻ _ : A, ENNReal.ofReal (1 / 2^40) ∂ρ) ?_ (by simp)
  apply lintegral_mono
  intro a
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by norm_num)]
  exact product40 t (base a) v rows hw

end Product

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
