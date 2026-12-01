module
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction
@[expose] public section

/-! Scalar output-error cells and the actual native Boolean/lane source
have the same coordinates. Successful execution derives their packing size.
A wrong corrected output is covered by increment, algebraic or opening-value
events, with no source truth or probability certificate assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionCells
open NativeGoldKeySwitchExtraction (Context Work)
open NativeGoldExtractionObligations (TerminalEquation WrongValue Nonvanishing source)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Cipher)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def coordinates (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val) :
    (MatrixFold.Cube work.claim.query.length × Fin (ctx.input.parameters 0).width.val) ≃ Fin (2*ctx.input.key.config.n.val) :=
  (Equiv.prodCongr (FlatMatrixFold.index work.claim.query.length) (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr size))
theorem coordinates_val (ctx : Context) (work : Work) (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (position : MatrixFold.Cube work.claim.query.length) (lane : Fin (ctx.input.parameters 0).width.val) :
    (coordinates ctx work size (position,lane)).val = lane.val+(ctx.input.parameters 0).width.val*(FlatMatrixFold.index work.claim.query.length position).val := rfl
def candidate (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (increment : Cipher goldilocksModulus ctx.input.key.config.n.val) :
    MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → NativeFields.Goldilocks :=
  fun position lane => NativeGoldKeySwitchOutputReduction.flat _ increment (coordinates ctx work size (position,lane))
theorem cell_at (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (maskSize : work.tables.1.values.length = 2*ctx.input.key.config.n.val)
    (targetSize : work.tables.2.values.length = 2*ctx.input.key.config.n.val)
    (increment : Cipher goldilocksModulus ctx.input.key.config.n.val)
    (position : MatrixFold.Cube work.claim.query.length) (lane : Fin (ctx.input.parameters 0).width.val) :
    NativeGoldKeySwitchOutputReduction.cell ctx.input work.tables increment (coordinates ctx work size (position,lane)) =
      some (candidate ctx work size increment position lane * source ctx work work.tables.1.values position lane -
        source ctx work work.tables.2.values position lane) := by
  have bound := (coordinates ctx work size (position,lane)).isLt
  have maskBound : (coordinates ctx work size (position,lane)).val < work.tables.1.values.length := by omega
  have targetBound : (coordinates ctx work size (position,lane)).val < work.tables.2.values.length := by omega
  simp only [NativeGoldKeySwitchOutputReduction.cell,source,NativeGoldPackedMeaning.value,candidate,coordinates_val,Nat.add_comm lane.val,
    Nat.mul_comm (FlatMatrixFold.index work.claim.query.length position).val (ctx.input.parameters 0).width.val] at *
  rw [List.getElem?_eq_getElem maskBound,List.getElem?_eq_getElem targetBound]
  simp only [Option.bind_some,Option.map_some,Option.getD_some]
theorem false_cell_iff (ctx : Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (maskSize : work.tables.1.values.length = 2*ctx.input.key.config.n.val)
    (targetSize : work.tables.2.values.length = 2*ctx.input.key.config.n.val)
    (increment : Cipher goldilocksModulus ctx.input.key.config.n.val) :
    (∃ position, NativeGoldKeySwitchOutputReduction.cell ctx.input work.tables increment position ≠ some 0) ↔
      Nonvanishing ctx work (candidate ctx work size increment) := by
  constructor
  · rintro ⟨position,wrong⟩
    let address := (coordinates ctx work size).symm position
    have same : coordinates ctx work size (address.1,address.2) = position := (coordinates ctx work size).apply_symm_apply position
    rw [←same,cell_at ctx work size maskSize targetSize] at wrong
    exact ⟨address.1,address.2,fun zero => wrong (congrArg some zero)⟩
  · rintro ⟨cell,lane,wrong⟩
    refine ⟨coordinates ctx work size (cell,lane),?_⟩
    rw [cell_at ctx work size maskSize targetSize]
    exact fun zero => wrong (Option.some.inj zero)

theorem initialized_size {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val ∧
      work.tables.1.values.length = 2*ctx.input.key.config.n.val ∧ work.tables.2.values.length = 2*ctx.input.key.config.n.val := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have prepared := NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,writes,maskAt,targetAt⟩ := NativeGoldKeySwitchWrites.extraction_origin ctx.input work.tables origin.tables
  have lengths := NativeGoldKeySwitchWrites.fold_lengths _ _ _ _ _ writes
  simp only [NativeGoldKeySwitchWrites.initial,List.length_set,List.length_replicate] at lengths
  have mask := NativeGoldKeySwitchTables.checked_spec _ _ _ _ maskAt
  have target := NativeGoldKeySwitchTables.checked_spec _ _ _ _ targetAt
  have domain := NativeGoldPackedFoldQuery.domain _ _ _ prepared.1
  have valid := NativeGoldPackedFold.validate_iff work.tables.1 |>.mp domain.1
  have maskLength : work.tables.1.values.length = 2*ctx.input.key.config.n.val := by rw [mask.2.2.1,List.length_set]; exact lengths.1
  have targetLength : work.tables.2.values.length = 2*ctx.input.key.config.n.val := by rw [target.2.2.1,List.length_set]; exact lengths.2
  exact ⟨by rw [domain.2.1,←mask.2.1,←valid.2.2.2]; exact maskLength,maskLength,targetLength⟩
theorem coverage {Memory : Type} (ctx : Context) [NeZero ctx.input.key.config.n.val]
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress))
    (shape : ctx.input.key.config.lwe.val ≤ ctx.input.key.config.n.val) (large : 2 ≤ ctx.input.key.config.n.val)
    (increment : Cipher goldilocksModulus ctx.input.key.config.n.val) (bits : ℕ) {levels : ℕ}
    (key : NativeKeySwitch.Key goldilocksModulus ctx.input.key.config.n.val levels) :
    ∃ (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
      (accSize : ctx.input.accumulator.val.length = 2*ctx.input.key.config.n.val) (outSize : ctx.input.outputA.val.length = ctx.input.key.config.lwe.val),
      output ctx.input outSize ≠ NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key (NativePBS.bias (cipher _ ctx.input.accumulator.val accSize))) →
      increment ≠ CanonicalKeySwitch.increment bits key ((NativePBS.bias (cipher _ ctx.input.accumulator.val accSize)) false) ∨
        (Nonvanishing ctx work (candidate ctx work size increment) ∧ TerminalEquation ctx work (candidate ctx work size increment)) ∨
          WrongValue ctx work (candidate ctx work size increment) := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have sizes := initialized_size ctx single memory world work progress computed
  obtain ⟨accSize,outSize,reduce⟩ := NativeGoldKeySwitchOutputReduction.wrong_canonical_output ctx.input work.tables shape large origin.tables increment bits key
  refine ⟨sizes.1,accSize,outSize,?_⟩
  intro wrong
  rcases reduce wrong with product | cell
  · exact Or.inl product
  · right
    exact NativeGoldExtractionObligations.initialized_events ctx single memory world work progress computed _
      ((false_cell_iff ctx work sizes.1 sizes.2.1 sizes.2.2 increment).mp cell)

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionCells
