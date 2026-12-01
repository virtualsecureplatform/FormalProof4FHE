module
public import FormalProof4FHE.HasteBoots.PackedLinearFirstZero
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
public import FormalProof4FHE.HasteBoots.QueryRectangularNativeMeaning
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts
@[expose] public section

/-! A false original canonical linear family that passes its actual common
query has a first-zero witness for one source-selected trusted relation.
The witness's matrix is read at its actual original compression-entry index. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldRadixLayout (Spec)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section
variable {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World) (reached : Reached Memory) (layout : Spec ctx reached)

abbrev Stop {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) :=
  PackedLinearFirstZero.Stop common.query.query
    (DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks))
    (OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (run program world).run.2)

theorem stopped {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (miss : OriginalGoldLinearCompression.Miss bundle stage ctx world reached layout program dummy single common) :
    Nonempty (Stop bundle stage ctx world reached layout program dummy single common) := by
  apply PackedLinearFirstZero.stopped common.query.query _ _ _ miss.2
  intro holds
  exact miss.1 ((DecompositionLinear.holds_iff _ _).mp holds)

theorem native_entry {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (stop : Stop bundle stage ctx world reached layout program dummy single common) :
    ∃ entry, reached.linearWork.compression.entries[stop.index]? = some entry ∧
      stop.pair = NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val entry.2 := by
  have selected := PackedLinearFirstZero.current stop
  have pairs := QueryRectangularNativeMeaning.interpreted_list _ _ _ _ common.sampled
  rw [pairs] at selected
  change ((reached.linearWork.compression.entries.map Prod.snd).map (NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val))[stop.index]? = _ at selected
  simp only [List.getElem?_map,Option.map_eq_some_iff] at selected
  obtain ⟨pair,⟨entry,atEntry,same⟩,value⟩ := selected
  subst pair
  exact ⟨entry,atEntry,value.symm⟩


theorem reader {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (cuts : OriginalGoldLinearContextCuts.AtFirst program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (stop : Stop bundle stage ctx world reached layout program dummy single common) :
    ∃ index : Fin reached.linearWork.bound.first.parameters.numVariables.val, index.val = stop.index ∧
      ∃ reader : NativeGoldLinearReaders.Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world
        reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 index.val,
        stop.pair = NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val reader.entry.2 ∧
        Nonempty (ProgramFirstStreamRead.First program world (NativeGoldLinearReaderCuts.phase reader).pending.input) := by
  let index : Fin reached.linearWork.bound.first.parameters.numVariables.val :=
    ⟨stop.index,by rw [cuts.2.1]; exact PackedLinearFirstZero.index_lt stop⟩
  obtain ⟨reader,selected,_⟩ := cuts.2.2 index
  obtain ⟨entry,atEntry,value⟩ := native_entry bundle stage ctx world reached layout program dummy single common stop
  have actual : reader.entry = entry := Option.some.inj (reader.atEntry.symm.trans atEntry)
  refine ⟨index,rfl,reader,?_,?_⟩
  · rw [actual]
    exact value
  · obtain ⟨first,_⟩ := selected
    exact ⟨first⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero
