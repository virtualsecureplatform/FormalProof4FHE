module
public import FormalProof4FHE.TFHE.PBSTripleRenew
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

abbrev Secret := (RoundIdx → Bool) × (Suffix → Fin 3)
abbrev Other := (Suffix → Word) × RightMask
abbrev Fixed := Secret × Other × Other
abbrev Random := Fixed × RingTape × Draw3
abbrev UniformGate := Base × RightMask × Masks
abbrev Rest := Other × Prefix
abbrev Errors3 := RowWords × (Word × Word) × (Word × Word)
abbrev Sample := Random × Errors3

def order (side : Bool) : Random ≃ UniformGate × Rest where
  toFun
    | ((k,l,r),R,p,q,W) =>
      let (x,y) := if side then (r,l) else (l,r)
      let (u,v) := if side then (q,p) else (p,q)
      (((k.1,k.2,x.1,W),x.2,splitMasks.symm (u,R)),y,v)
  invFun
    | (((k,h,z,W),y,M),o,v) =>
      let (p,R) := splitMasks M
      if side then (((k,h),o,(z,y)),R,v,p,W) else (((k,h),(z,y),o),R,p,v,W)
  left_inv := by
    rintro ⟨⟨k,l,r⟩,R,p,q,W⟩
    cases side <;> simp
  right_inv := by
    rintro ⟨⟨⟨k,h,z,W⟩,y,M⟩,o,v⟩
    cases side <;> simp

theorem uniformEquiv {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] (e : A ≃ B) :
    MeasurePreserving e (uniform A) (uniform B) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show e ⁻¹' {b} = {e.symm b} by ext a; simp [Equiv.eq_symm_apply],uniform_singleton,uniform_singleton,Fintype.card_congr e]

variable (rows : RowLaws stock)
def pairNoise : Measure (Word × Word) := (operand rows).prod (operand rows)
def law : Measure Sample := (uniform Random).prod
  ((Measure.pi (rowLaw rows)).prod ((pairNoise rows).prod (pairNoise rows)))

def gate (side : Bool) (w : Sample) : Gates.StockDraw :=
  let u := (order side w.1).1
  (u.1,u.2.1,u.2.2,w.2.1,if side then w.2.2.2 else w.2.2.1)

theorem gateLaw (side : Bool) :
    MeasurePreserving (gate side) (law rows) (Gates.stockExperiment rows) := by
  have hu : MeasurePreserving (fun w => (order side w).1) (uniform Random)
      ((uniform Base).prod ((uniform RightMask).prod (uniform Masks))) := by
    have ht := uniformEquiv (order side)
    rw [uniform_prod (α := UniformGate) (β := Rest)] at ht
    rw [← uniform_prod,← uniform_prod]
    exact measurePreserving_fst.comp ht
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  have he : MeasurePreserving (fun w : (Word × Word) × Word × Word =>
      if side then w.2 else w.1) ((pairNoise rows).prod (pairNoise rows)) (pairNoise rows) := by
    cases side
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hm := hu.prod ((MeasurePreserving.id (Measure.pi (rowLaw rows))).prod he)
  have h₁ := measurePreserving_prodAssoc (uniform Base)
    ((uniform RightMask).prod (uniform Masks)) (samples rows)
  have h₂ := (MeasurePreserving.id (uniform Base)).prod
    (measurePreserving_prodAssoc (uniform RightMask) (uniform Masks) (samples rows))
  exact h₂.comp (h₁.comp hm)

variable (t : Twiddles)
def childFail (side : Bool) (i j : Bool) (w : Sample) :=
  outside44 (outputPhase t .nand i j (gate side w)) (Gate.nand.truth i j)

theorem child41 (side i j : Bool) :
    (law rows).real (Set.ofPred (childFail t side i j)) ≤ 1/2^41 := by
  have h := (gateLaw rows side).hasLaw
  have he := h.measureReal_eq (p := fun v => outside44
    (outputPhase t .nand i j v) (Gate.nand.truth i j)) ((Set.to_countable _).measurableSet)
  exact he.le.trans (jointOutput41 t .nand i j rows)

theorem children40 (i j k l : Bool) :
    (law rows).real {w | childFail t false i j w ∨ childFail t true k l w} ≤ 1/2^40 := by
  exact (measureReal_union_le _ _).trans ((add_le_add
    (child41 rows t false i j) (child41 rows t true k l)).trans (by norm_num))

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
