module
public import FormalProof4FHE.TFHE.PBSSignedRenewal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Projected
noncomputable section
variable (g : Gate) (rows : RowLaws stock)

/-- On renewal, the right input error is carried by the displaced center.
The unused second error coordinate is integrated out. -/
def left (x : ℝ) := g.combine (x,0)

theorem measurable_left : Measurable (left g) :=
  g.measurable_combine.comp (measurable_id.prodMk measurable_const)

def leftLaw : InputLaw (params stock g) where
  measure := rows.br.measure.map (left g)
  prob := (Measure.isProbabilityMeasure_map_iff (measurable_left g).aemeasurable).mpr inferInstance
  proxy := g.variance stock
  value := g.proxy_eq stock
  estimate := by
    have h : HasSubgaussianMGF (left g) (g.variance stock) rows.br.measure := by
      have he : left g = fun x => (g.form.left:ℝ)*quantize 32 x := by
        funext x
        simp [left,Gate.combine,show quantize 32 0 = 0 by simp [quantize]]
      rw [he]
      have hu := rows.br.estimate.const_mul g.form.left
      refine ⟨hu.integrable_exp_mul, fun t => (hu.mgf_le t).trans ?_⟩
      apply Real.exp_le_exp.mpr
      unfold Gate.variance
      rw [NNReal.coe_add]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    apply h.congr_identDistrib
    refine ⟨(measurable_left g).aemeasurable, (quantize_measurable 32).aemeasurable, ?_⟩
    rw [Measure.map_map (quantize_measurable _) (measurable_left g)]
    exact congrArg (fun f => rows.br.measure.map f) (funext fun x => (g.quantize_combine (x,0)).symm)

def single (v : Samples) := assemble g (v.1,v.2.1,toWord 32 0)

theorem single_law :
    (samples rows).map (single g) = Measure.pi (wordLaw (leftLaw g rows).measure rows) := by
  let law := wordLaw (leftLaw g rows).measure rows
  let e := (MeasurableEquiv.piOptionEquivProd (fun k => TorusWord (precision stock k))).symm
  let f := fun z : Word => mix g (z,toWord 32 0)
  have hm : ((operand rows).prod (operand rows)).map (f ∘ Prod.fst) = law none := by
    rw [← Measure.map_map (measurable_of_countable _) measurable_fst, measurePreserving_fst.map_eq]
    change (rows.br.measure.map (toWord 32)).map f =
      (rows.br.measure.map (left g)).map (toWord 32)
    rw [Measure.map_map (measurable_of_countable _) (toWord_measurable _),
      Measure.map_map (toWord_measurable _) (measurable_left _)]
    exact congrArg (fun u => rows.br.measure.map u) (funext fun x => mix_sample g (x,0))
  have h : rowLaw rows = fun i : RowSlot => law (some i) := by
    funext i
    cases i <;> rfl
  change (samples rows).map (e ∘ Prod.map id (f ∘ Prod.fst)) = Measure.pi law
  erw [← Measure.map_map e.measurable (measurable_of_countable _), samples,
    ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable (f ∘ Prod.fst)), Measure.map_id,
    hm, h]
  have (i : Slot stock) : IsProbabilityMeasure (law i) := by
    have := (leftLaw g rows).prob
    exact (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance
  exact Measure.pi_map_piOptionEquivProd law

variable (freshBoth : Bool)
def input := if freshBoth then incoming stock g rows else leftLaw g rows
def tape := if freshBoth then assemble g else single g

theorem inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : Ω → Samples}
    (hd : HasLaw d (samples rows) μ) :
    HasLaw (tape g freshBoth ∘ d) (Measure.pi (wordLaw (input g rows freshBoth).measure rows)) μ := by
  cases freshBoth
  · have h : HasLaw (single g) (Measure.pi (wordLaw (leftLaw g rows).measure rows)) (samples rows) :=
      ⟨(measurable_of_countable _).aemeasurable,single_law g rows⟩
    exact h.comp hd
  · exact sample_law g rows hd

theorem in_eq :
    samplingLaw (params stock g) (input g rows freshBoth).measure (rowLaws stock g rows) =
    samplingLaw stock (input g rows freshBoth).measure rows := by
  apply congrArg (fun ν => Measure.pi (ι := Slot stock) (α := fun _ => ℝ) ν)
  funext k
  rcases k with _ | (_|_) <;> rfl
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
