module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber
@[expose] public section

/-! The entire original ordered decoder family is fixed on the actual
receipt-completed fiber. Source count and canonical digit count come from
equal current pending bytes and original layout facts, not supplied matches. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber
open ClassicalGoldRoleBundle (Bundle Stage)
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeGoldLinearPairFiber (Ready)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem family {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx otherContext : Context) (world other : World) (work otherWork : Prepared)
    (left : Ready program bundle stage ctx world work) (right : Ready program bundle stage otherContext other otherWork)
    (j : Fin work.bound.first.parameters.numVariables.val) (otherJ : Fin otherWork.bound.first.parameters.numVariables.val)
    (current : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 j.val)
    (otherCurrent : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression (run program other).run.2 otherJ.val)
    (same : (phase current).pending.input = (phase otherCurrent).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase current).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (dummy : NativeRootMessage.Digest) :
    ∃ count : ctx.sources.val.length = otherContext.sources.val.length, ∀ source : Fin ctx.sources.val.length,
      OriginalGoldLinearContextCuts.source bundle stage ctx world dummy (run program world).run.2 source =
        OriginalGoldLinearContextCuts.source bundle stage otherContext other dummy (run program other).run.2 (Fin.cast count source) := by
  have matched := NativeGoldLinearMatchedSlots.binding program program ctx otherContext world other work otherWork left.1 right.1 j otherJ current otherCurrent same
  refine ⟨matched.2.2.2,?_⟩
  intro source
  exact NativeGoldLinearMatchedSlots.source_on_fiber program bundle stage ctx otherContext world other work otherWork left.1 right.1
    left.2.2.2 right.2.2.2 j otherJ current otherCurrent same first
    (ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix first.position program candidate) world other fiber)
    source (Fin.cast matched.2.2.2 source) rfl dummy

theorem original_tables {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx otherContext : NativeGoldRadixProgram.Context) (world other : World)
    (reached otherReached : NativeGoldRadixProgram.Reached Memory)
    (layout : NativeGoldRadixLayout.Spec ctx reached) (otherLayout : NativeGoldRadixLayout.Spec otherContext otherReached)
    (left : Ready program bundle stage (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (right : Ready program bundle stage (NativeGoldRadixProgram.linearContext otherContext otherReached.assembly otherReached.relations) other otherReached.linearWork)
    (j : Fin reached.linearWork.bound.first.parameters.numVariables.val) (otherJ : Fin otherReached.linearWork.bound.first.parameters.numVariables.val)
    (current : Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 j.val)
    (otherCurrent : Reader otherReached.linearWork.bound.first.parameters.width otherContext.runtime.fieldFuel other otherReached.linearWork.bound.parent otherReached.linearWork.compression (run program other).run.2 otherJ.val)
    (same : (phase current).pending.input = (phase otherCurrent).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase current).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (dummy : NativeRootMessage.Digest) :
    reached.bound.geometry.digits.val = otherReached.bound.geometry.digits.val ∧
      HEq (OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (run program world).run.2)
        (OriginalGoldLinearCompression.tables bundle stage otherContext other otherReached otherLayout dummy (run program other).run.2) := by
  obtain ⟨count,sources⟩ := family program bundle stage _ _ world other _ _ left right j otherJ current otherCurrent same first fiber dummy
  have sizes := count
  change reached.assembly.linear.val.length = otherReached.assembly.linear.val.length at sizes
  rw [layout.linearCount,otherLayout.linearCount] at sizes
  have digits : reached.bound.geometry.digits.val = otherReached.bound.geometry.digits.val := by omega
  have domain : 2*reached.bound.geometry.digits.val+2 = 2*otherReached.bound.geometry.digits.val+2 := by omega
  have values : ∀ factor : Fin (2*reached.bound.geometry.digits.val+2),
      OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (run program world).run.2 factor =
        OriginalGoldLinearCompression.tables bundle stage otherContext other otherReached otherLayout dummy (run program other).run.2 (Fin.cast domain factor) := by
    intro factor
    rw [OriginalGoldLinearContextCuts.tables_eq_source,OriginalGoldLinearContextCuts.tables_eq_source]
    have position : Fin.cast count (Fin.cast layout.linearCount.symm factor) =
        Fin.cast otherLayout.linearCount.symm (Fin.cast domain factor) := by apply Fin.ext; rfl
    exact (sources (Fin.cast layout.linearCount.symm factor)).trans
      (congrArg (fun slot => OriginalGoldLinearContextCuts.source bundle stage
        (NativeGoldRadixProgram.linearContext otherContext otherReached.assembly otherReached.relations)
        other dummy (run program other).run.2 slot) position)
  have transfer {V : Type} {n m : ℕ} (equal : n = m) (left : Fin n → V) (right : Fin m → V)
      (values : ∀ index, left index = right (Fin.cast equal index)) : HEq left right := by
    cases equal
    exact heq_of_eq (funext values)
  exact ⟨digits,transfer domain _ _ values⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearSourceFiber
