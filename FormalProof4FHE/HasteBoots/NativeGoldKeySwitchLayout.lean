module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites
@[expose] public section

/-! Complete scalar layout of actual constructed extraction tables. Every
selected getter and every unused zero is proved from the original writes.
These are constructor consequences, not input certificates for a verifier. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeGoldKeySwitchWrites (initial positions step)
open NativeFieldRepresentation (GoldWord)

structure Facts (ctx : Input) (tables : Table × Table) (bias : GoldWord) : Prop where
  maskLength : tables.1.values.length = 2*ctx.key.config.n.val
  targetLength : tables.2.values.length = 2*ctx.key.config.n.val
  maskZero : tables.1.values[0]? = some 1
  targetZero : tables.2.values[0]? = ctx.outputA.val[0]?
  maskBody : tables.1.values[ctx.key.config.n.val]? = some 1
  targetBody : tables.2.values[ctx.key.config.n.val]? = (ctx.accumulator.val[ctx.key.config.n.val]?).map
    (fun body => NativeGoldArithmetic.sub (NativeGoldArithmetic.sub ctx.outputB body) bias)
  selected : ∀ i, 0 < i → i < ctx.key.config.lwe.val →
    tables.1.values[ctx.key.config.n.val-i]? = some 1 ∧
      tables.2.values[ctx.key.config.n.val-i]? = (ctx.outputA.val[i]?).map NativeGoldArithmetic.neg
  padding : ∀ position, position < 2*ctx.key.config.n.val → position ≠ 0 → position ≠ ctx.key.config.n.val →
    ¬(position < ctx.key.config.n.val ∧ ctx.key.config.n.val-position < ctx.key.config.lwe.val) →
      tables.1.values[position]? = some 0 ∧ tables.2.values[position]? = some 0

theorem constructed (ctx : Input) (tables : Table × Table)
    (shape : ctx.key.config.lwe.val ≤ ctx.key.config.n.val)
    (computed : NativeGoldKeySwitchTables.extraction ctx = some tables) :
    ∃ bias lut, NativeGoldPbsPublicInputs.lut ctx.key.config.n 1 = some lut ∧ lut[0]? = some bias ∧ Facts ctx tables bias := by
  obtain ⟨_,outputLength,first,body,bias,lut,buffers,firstAt,bodyAt,lutAt,biasAt,writes,maskAt,targetAt⟩ :=
    NativeGoldKeySwitchWrites.extraction_origin ctx tables computed
  have positiveDimension : 0 < ctx.key.config.lwe.val := by
    rw [←outputLength]
    exact List.length_pos_of_mem (List.mem_of_getElem? firstAt)
  have positive : 0 < ctx.key.config.n.val := by omega
  have lengths := NativeGoldKeySwitchWrites.fold_lengths _ _ _ _ _ writes
  simp only [initial,List.length_set,List.length_replicate] at lengths
  have mask := NativeGoldKeySwitchTables.checked_spec _ _ _ _ maskAt
  have target := NativeGoldKeySwitchTables.checked_spec _ _ _ _ targetAt
  have zero := NativeGoldKeySwitchWrites.fold_preserves _ _ _ _ _ 0 writes (by
    intro i member
    have bounds := (NativeGoldKeySwitchWrites.positions_mem _ _).mp member
    omega)
  have zeroMask : buffers.1[0]? = some 1 := by
    rw [zero.1]
    exact List.getElem?_set_eq_of_lt _ (by simp only [List.length_replicate]; omega)
  have zeroTarget : buffers.2[0]? = some first := by
    rw [zero.2]
    exact List.getElem?_set_eq_of_lt _ (by simp only [List.length_replicate]; omega)
  refine ⟨bias,lut,lutAt,biasAt,?_⟩
  constructor
  · rw [mask.2.2.1,List.length_set]
    exact lengths.1
  · rw [target.2.2.1,List.length_set]
    exact lengths.2
  · rw [mask.2.2.1,List.getElem?_set_ne (by omega)]
    exact zeroMask
  · rw [target.2.2.1,List.getElem?_set_ne (by omega),firstAt]
    exact zeroTarget
  · rw [mask.2.2.1]
    exact List.getElem?_set_eq_of_lt _ (by omega)
  · rw [target.2.2.1,bodyAt,Option.map_some]
    exact List.getElem?_set_eq_of_lt _ (by omega)
  · intro i nonzero inside
    obtain ⟨value,valueAt,selectedMask,selectedTarget⟩ := NativeGoldKeySwitchWrites.fold_selected _ _ _ _ _ i
      (by omega) ((NativeGoldKeySwitchWrites.positions_mem _ _).mpr ⟨nonzero,inside⟩)
      (by simp only [initial,List.length_set,List.length_replicate]; omega)
      (by simp only [initial,List.length_set,List.length_replicate]; omega) writes
    constructor
    · rw [mask.2.2.1,List.getElem?_set_ne (by omega)]
      exact selectedMask
    · rw [target.2.2.1,List.getElem?_set_ne (by omega),valueAt,Option.map_some]
      exact selectedTarget
  · intro position bound nonzero notBody unselected
    have untouched := NativeGoldKeySwitchWrites.fold_preserves _ _ _ _ _ position writes (by
      intro i member same
      have bounds := (NativeGoldKeySwitchWrites.positions_mem _ _).mp member
      apply unselected
      constructor <;> omega)
    constructor
    · rw [mask.2.2.1,List.getElem?_set_ne notBody.symm,untouched.1]
      simp only [initial,List.getElem?_set_ne nonzero.symm,List.getElem?_replicate,ite_eq_left bound]
    · rw [target.2.2.1,List.getElem?_set_ne notBody.symm,untouched.2]
      simp only [initial,List.getElem?_set_ne nonzero.symm,List.getElem?_replicate,ite_eq_left bound]

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout
