module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero
@[expose] public section

/-! The actual intermediate nonzero stopping table is fixed on the refined
native first-read fiber. Both source factories, preceding raw matrices and
the trusted relation selector remain those of the original executions. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearResidualFiber
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldRadixLayout (Spec)
open NativeGoldLinearPairFiber (Ready)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem table_heq {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx otherContext : Context) (world other : World) (reached otherReached : Reached Memory)
    (layout : Spec ctx reached) (otherLayout : Spec otherContext otherReached)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (otherCommon : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext otherContext otherReached.assembly otherReached.relations)
      single other otherReached.linearWork otherReached.linear)
    (left : Ready program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (right : Ready program bundle stage (linearContext otherContext otherReached.assembly otherReached.relations) other otherReached.linearWork)
    (stop : OriginalGoldLinearFirstZero.Stop bundle stage ctx world reached layout program dummy single common)
    (otherStop : OriginalGoldLinearFirstZero.Stop bundle stage otherContext other otherReached otherLayout program dummy single otherCommon)
    (j : Fin reached.linearWork.bound.first.parameters.numVariables.val) (otherJ : Fin otherReached.linearWork.bound.first.parameters.numVariables.val)
    (current : Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 j.val)
    (otherCurrent : Reader otherReached.linearWork.bound.first.parameters.width otherContext.runtime.fieldFuel other otherReached.linearWork.bound.parent otherReached.linearWork.compression (run program other).run.2 otherJ.val)
    (atStop : j.val = stop.index) (otherAtStop : otherJ.val = otherStop.index)
    (same : (phase current).pending.input = (phase otherCurrent).pending.input)
    (bits : ctx.input.config.bits = otherContext.input.config.bits)
    (first : ProgramFirstStreamRead.First program world (phase current).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) : HEq stop.table otherStop.table := by
  have sources := OriginalGoldLinearSourceFiber.original_tables program bundle stage ctx otherContext world other reached otherReached
    layout otherLayout left right j otherJ current otherCurrent same first fiber dummy
  have matched := NativeGoldLinearMatchedSlots.binding program program _ _ world other _ _ left.1 right.1 j otherJ current otherCurrent same
  have index : stop.index = otherStop.index := by
    have ordinal := matched.2.2.1
    omega
  have raw := NativeGoldLinearPairFiber.pair_prefix program bundle stage _ _ world other _ _ left right j otherJ current otherCurrent
    same first fiber safe otherSafe collisionSafe
  have queries : common.query.query.toList.take stop.index = otherCommon.query.query.toList.take stop.index := by
    rw [QueryRectangularNativeMeaning.interpreted_list _ _ _ _ common.sampled,
      QueryRectangularNativeMeaning.interpreted_list _ _ _ _ otherCommon.sampled]
    change (reached.linearWork.compression.pairs.map _).take stop.index = (otherReached.linearWork.compression.pairs.map _).take stop.index
    rw [←List.map_take,←List.map_take,←atStop]
    exact congrArg (List.map (NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val)) raw
  have transfer (d e : ℕ) (digits : d = e) (radix otherRadix : Goldilocks) (radices : radix = otherRadix)
      (values : Fin (2*d+2) → MatrixFold.Cube (parameters bundle stage).numVariables.val → Fin (parameters bundle stage).width.val → Goldilocks)
      (otherValues : Fin (2*e+2) → MatrixFold.Cube (parameters bundle stage).numVariables.val → Fin (parameters bundle stage).width.val → Goldilocks)
      (leftStop : PackedLinearFirstZero.Stop common.query.query (DecompositionLinear.relations (d := d) radix) values)
      (rightStop : PackedLinearFirstZero.Stop otherCommon.query.query (DecompositionLinear.relations (d := e) otherRadix) otherValues)
      (sameValues : HEq values otherValues) (sameIndex : leftStop.index = rightStop.index)
      (samePrefix : common.query.query.toList.take leftStop.index = otherCommon.query.query.toList.take leftStop.index) : HEq leftStop.table rightStop.table := by
    cases digits
    cases radices
    exact PackedLinearFirstZero.table_heq leftStop rightStop (eq_of_heq sameValues) sameIndex samePrefix
  exact transfer _ _ sources.1 _ _ (congrArg (fun value => (NativeGoldPbsDigits.radix value : Goldilocks)) bits)
    _ _ stop otherStop sources.2 index queries

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearResidualFiber
