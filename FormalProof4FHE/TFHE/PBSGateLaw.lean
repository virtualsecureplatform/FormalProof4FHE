module

public import FormalProof4FHE.TFHE.PBSGateMask

@[expose] public section

/-! Primitive word experiment for a two-input gate. The two input
errors are drawn separately. Their weighted sum is computed modulo
2^32. No sampler is asked to produce the law of a combined error. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Projected
open scoped BigOperators

noncomputable section

namespace Gates

abbrev RowSlot := (Fin (ksTerms stock) × Fin (halfStep stock.ksBits)) ⊕ Fin (brTerms stock)
abbrev RowWords := (i : RowSlot) → TorusWord (precision stock (some i))
abbrev Samples := RowWords × Word × Word

variable (g : Gate) (rows : RowLaws stock)

def mix (z : Word × Word) : Word :=
  (BitVec.ofInt 32 (g.form.left * z.1.val + g.form.right * z.2.val)).toFin

theorem mix_mod (z : Word × Word) :
    ((mix g z).val:ℤ) ≡ g.form.left * z.1.val + g.form.right * z.2.val [ZMOD 2^32] := by
  change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD _]
  rw [Native.unsigned]
  exact Int.emod_emod _ _

theorem mix_sample (z : ℝ × ℝ) :
    mix g (toWord 32 z.1, toWord 32 z.2) = toWord 32 (g.combine z) := by
  apply Fin.ext
  change (BitVec.ofInt 32 _).toNat = (BitVec.ofInt 32 _).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [word_value]
  exact congrArg Int.toNat (g.combined_word z).symm

def assemble (v : Samples) : WordTape stock :=
  (MeasurableEquiv.piOptionEquivProd (fun k => TorusWord (precision stock k))).symm
    (v.1, mix g v.2)

theorem input_slot (v : Samples) : values (assemble g v) none = (mix g v.2).val := rfl

theorem row_slot (v : Samples) (i : RowSlot) : values (assemble g v) (some i) = (v.1 i).val := rfl

theorem input_body (s : Setup stock) (y : Gate.Mask stock) (a b : Bool)
    (m : Masks) (v : Samples) :
    ((drawSetup g s y m).input (g.center a b) (values (assemble g v))).body =
      (g.form.left * Gate.bodyWord s (leftMask s (splitMasks m).1) a v.2.1.val +
       g.form.right * Gate.bodyWord s y b v.2.2.val + g.form.offset * 2^29) % 2^32 :=
  g.combined_body_word s (leftMask s (splitMasks m).1) y a b v.2.1.val v.2.2.val
    (values (assemble g v)) (mix_mod g v.2)

def rowLaw (i : RowSlot) := wordLaw rows.br.measure rows (some i)
def operand := rows.br.measure.map (toWord 32)

def samples : Measure Samples := (Measure.pi (rowLaw rows)).prod
  ((operand rows).prod (operand rows))

instance rowLaw_prob (i : RowSlot) : IsProbabilityMeasure (rowLaw rows i) :=
  word_prob (fresh rows) rows _

instance operand_prob : IsProbabilityMeasure (operand rows) :=
  (Measure.isProbabilityMeasure_map_iff (toWord_measurable 32).aemeasurable).mpr inferInstance

instance samples_prob : IsProbabilityMeasure (samples rows) := by
  unfold samples
  infer_instance

theorem mix_law :
    ((operand rows).prod (operand rows)).map (mix g) =
      wordLaw (g.distribution stock rows.br) rows none := by
  change ((rows.br.measure.map _).prod (rows.br.measure.map _)).map _ =
    ((rows.br.measure.prod rows.br.measure).map g.combine).map (toWord 32)
  rw [Measure.map_prod_map _ _ (toWord_measurable _) (toWord_measurable _),
    Measure.map_map (measurable_of_countable _) ((toWord_measurable _).prodMap (toWord_measurable _)),
    Measure.map_map (toWord_measurable _) g.measurable_combine]
  exact congrArg (Measure.map · _) (funext (mix_sample g))

theorem word_prob' (k : Slot stock) :
    IsProbabilityMeasure (wordLaw (g.distribution stock rows.br) rows k) :=
  (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance

attribute [local instance] word_prob'

theorem assemble_law :
    (samples rows).map (assemble g) = Measure.pi (wordLaw (g.distribution stock rows.br) rows) := by
  let law := wordLaw (g.distribution stock rows.br) rows
  let e := (MeasurableEquiv.piOptionEquivProd (fun k => TorusWord (precision stock k))).symm
  have h : rowLaw rows = fun i : RowSlot => law (some i) := by
    funext i
    cases i <;> rfl
  change (samples rows).map (e ∘ Prod.map id (mix g)) = Measure.pi law
  erw [← Measure.map_map e.measurable (measurable_of_countable _), samples,
    ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable (mix g)), Measure.map_id,
    mix_law, h]
  exact Measure.pi_map_piOptionEquivProd law

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
