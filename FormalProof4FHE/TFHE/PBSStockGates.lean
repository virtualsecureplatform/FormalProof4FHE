module

public import FormalProof4FHE.TFHE.PBSGateBound
public import FormalProof4FHE.TFHE.PBSKeySampling

@[expose] public section

/-! Stock TFHEpp gates at 2⁻⁴⁰ from primitive draws. One call with two
fresh operands and an independent evaluation key. The same event covers
both the truth table and the extracted phase. No Gaussian law on any
accumulated error and no fresh draw for any rounding term. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

namespace Gates

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) {l : Limits}

section Source

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : Ω → Samples}

attribute [local instance] word_prob'

omit [IsProbabilityMeasure μ] in
theorem sample_law (hd : HasLaw d (samples rows) μ) :
    HasLaw (assemble g ∘ d) (Measure.pi (wordLaw (g.distribution stock rows.br) rows)) μ := by
  have h : HasLaw (assemble g) (Measure.pi (wordLaw (g.distribution stock rows.br) rows))
      (samples rows) := ⟨(measurable_of_countable _).aemeasurable, assemble_law g rows⟩
  exact h.comp hd

/-- Both operand words have the marginal law of a freshly encrypted
level-1 TLWE error. They and the complete switching and rotation tables
are independent. The mask source is independent of the entire tuple. -/
theorem source_bound (ok : l.check g = true) (hk : FitsKey l s)
    (hd : HasLaw d (samples rows) μ) (m : MaskSource μ) (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/(l.d:ℝ))} ≤ 3/2^43 := by
  have h := sample_law g rows hd
  let src : WordSource μ (g.distribution stock rows.br) rows :=
    ⟨_, (coords h).1, (coords h).2⟩
  exact bound t g a b s rows y ok hk src m
    (hi.comp measurable_id (measurable_of_countable (assemble g)))

/-- Fixed arbitrary admissible secret, both suffix masks, switching masks
and the second prefix mask. The first prefix and ring masks are fresh. -/
theorem primitive40 (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/21)} ≤ 1/2^40 := by
  have h := source_bound t g a b s rows y (fixed_check g) (all_keys s) hd m hi
  simpa only [fixed, Nat.cast_ofNat] using h.trans (show (3:ℝ)/2^43 ≤ 1/2^40 by norm_num)

end Source

abbrev Draw := Masks × Samples

def experiment : Measure Draw := (uniform Masks).prod (samples rows)

instance experiment_prob : IsProbabilityMeasure (experiment rows) := by
  unfold experiment
  infer_instance

def masks : MaskSource (experiment rows) := by
  have hm : HasLaw Prod.fst (Measure.pi (fun _ : MaskSlot => uniform Word)) (experiment rows) :=
    by rw [uniform_pi]; exact measurePreserving_fst.hasLaw
  exact ⟨Prod.fst, (coords hm).1, (coords hm).2⟩

theorem independent : IndepFun (masks rows).draw Prod.snd (experiment rows) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr
  change Measure.map id (experiment rows) = _
  rw [Measure.map_id, experiment, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]

theorem product_bound (ok : l.check g = true) (hk : FitsKey l s) :
    (experiment rows).real {v | failure t g a b (drawSetup g s y v.1)
      (values (assemble g v.2)) (1/(l.d:ℝ))} ≤ 3/2^43 :=
  source_bound t g a b s rows y ok hk measurePreserving_snd.hasLaw (masks rows) (independent rows)

theorem product40 :
    (experiment rows).real {v | failure t g a b (drawSetup g s y v.1)
      (values (assemble g v.2)) (1/21)} ≤ 1/2^40 :=
  primitive40 t g a b s rows y measurePreserving_snd.hasLaw (masks rows) (independent rows)

/-- The remaining high input mask contains its own prefix and suffix. -/
abbrev RightMask := Prefix × (Suffix → Word)
abbrev StockDraw := Base × RightMask × Draw

def rightMask (v : RightMask) : Gate.Mask stock :=
  ⟨fun i => (v.1 i).val, fun i => (v.2 i).val⟩

def stockExperiment : Measure StockDraw :=
  (uniform Base).prod ((uniform RightMask).prod (experiment rows))

instance stockExperiment_prob : IsProbabilityMeasure (stockExperiment rows) := by
  unfold stockExperiment
  infer_instance

def stockSetup (v : StockDraw) : Setup stock :=
  drawSetup g (baseSetup v.1) (rightMask v.2.1) v.2.2.1

def stockErrors (v : StockDraw) := values (assemble g v.2.2.2)

def stockFailure (v : StockDraw) (radius : ℝ) : Prop :=
  failure t g a b (stockSetup g v) (stockErrors g v) radius

theorem average {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (ρ : Measure A) (ν : Measure B) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {q : ℝ} (hq : 0 ≤ q) (event : A × B → Prop) (h : ∀ a, ν.real {b | event (a,b)} ≤ q) :
    (ρ.prod ν).real {v | event v} ≤ q := by
  rw [measureReal_def, Measure.prod_apply ((Set.to_countable _).measurableSet)]
  apply ENNReal.toReal_le_of_le_ofReal hq
  refine le_trans (b := ∫⁻ _ : A, ENNReal.ofReal q ∂ρ) ?_ (by simp)
  apply lintegral_mono
  intro a
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) hq]
  exact h a

/-- Stock subset keys, including the same 630 binary secret coefficients
at both levels, independent ternary suffix, two independent high input
masks, and independent switching and ring masks. The probability also
includes all freshly sampled input and evaluation-key errors. -/
theorem stock41 :
    (stockExperiment rows).real {v | stockFailure t g a b v (1/32)} ≤ 1/2^41 := by
  have hk : (stockExperiment rows).real
      {v | ¬ FitsKey Gates.sampled (baseSetup v.1)} ≤ 1/2^43 := by
    have hf : HasLaw Prod.fst (uniform Base) (stockExperiment rows) := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey Gates.sampled (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    exact key_tail
  have hb : (stockExperiment rows).real {v | FitsKey Gates.sampled (baseSetup v.1) ∧
      stockFailure t g a b v (1/32)} ≤ 3/2^43 := by
    apply average
    · norm_num
    intro u
    by_cases h : FitsKey Gates.sampled (baseSetup u)
    · simp only [h, true_and]
      apply average
      · norm_num
      intro r
      simpa only [stockFailure, stockSetup, stockErrors, Gates.sampled, Nat.cast_ofNat] using
        product_bound t g a b (baseSetup u) rows (rightMask r) (sampled_check g) h
    · norm_num [h]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hb).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h, bad⟩

theorem stock40 :
    (stockExperiment rows).real {v | stockFailure t g a b v (1/32)} ≤ 1/2^40 :=
  (stock41 t g a b rows).trans (by norm_num)

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
