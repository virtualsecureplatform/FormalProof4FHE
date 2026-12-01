module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearSequence
@[expose] public section

/-! Equal retained coefficient lists reconstruct the literal native raw
matrices. All earlier original pairs therefore agree on a receipt-completed
first-read fiber outside the same coverage and collision events. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber
open ClassicalGoldRoleBundle (Bundle Stage)
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeGoldNttRelationSampling (Draw Compression)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

def Ready {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  NativeGoldLinearProgramViews.Views program ctx world work ∧
  NativeGoldLinearProgramSequence.Ordered program ctx world work ∧
  NativeGoldLinearProgramLineage.Facts program ctx world work ∧
  OriginalGoldLinearContextCuts.AtFirst program bundle stage ctx world work

theorem radix_ready {A Memory : Type} (bundle : Bundle) (stage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original stage) (helper : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3)
    (program : Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (models : ConstructedGoldClassicalLinearSequence.RadixModels bundle stage helperStage original helper program ctx single world reached after) :
    Ready program bundle stage (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork :=
  ⟨models.1.1.2,models.2,models.1.2,models.1.1.1.2⟩

theorem raw_of_values {width otherWidth : NativeUsizeMessage.Usize} {fuel otherFuel : ℕ} {world other : World}
    {base otherBase : NativeTranscript.Transcript} {after otherAfter : Compression} {log otherLog : List NativeTranscript.Observation}
    {index otherIndex : ℕ} (left : Reader width fuel world base after log index)
    (right : Reader otherWidth otherFuel other otherBase otherAfter otherLog otherIndex)
    (values : left.entry.1.state.values = right.entry.1.state.values) : left.entry.2 = right.entry.2 := by
  have words : left.entry.1.values = right.entry.1.values := congrArg (List.map NativePrimeRequest.goldWord) values
  have pairs := left.checked.2
  rw [words,right.checked.2] at pairs
  exact Option.some.inj pairs.symm

theorem pair_prefix {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx otherContext : Context) (world other : World) (work otherWork : Prepared)
    (left : Ready program bundle stage ctx world work) (right : Ready program bundle stage otherContext other otherWork)
    (j : Fin work.bound.first.parameters.numVariables.val) (otherJ : Fin otherWork.bound.first.parameters.numVariables.val)
    (current : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 j.val)
    (otherCurrent : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression (run program other).run.2 otherJ.val)
    (same : (phase current).pending.input = (phase otherCurrent).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase current).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    work.compression.pairs.take j.val = otherWork.compression.pairs.take j.val := by
  have matched := NativeGoldLinearMatchedSlots.binding program program ctx otherContext world other work otherWork left.1 right.1 j otherJ current otherCurrent same
  have ordinal : j.val = otherJ.val := matched.2.2.1
  have leftBound := (left.2.1 j current).1
  have rightBound := (right.2.1 otherJ otherCurrent).1
  simp only [List.drop_zero] at leftBound rightBound
  apply List.ext_getElem
  · simp only [Compression.pairs,List.length_take,List.length_map,Nat.min_eq_left leftBound]
    rw [ordinal,Nat.min_eq_left rightBound]
  · intro i inside otherInside
    have less : i < j.val := by
      simp only [List.length_take] at inside
      omega
    let earlierIndex : Fin work.bound.first.parameters.numVariables.val := ⟨i,by have := j.isLt; omega⟩
    let otherIndex : Fin otherWork.bound.first.parameters.numVariables.val := ⟨i,by have := otherJ.isLt; omega⟩
    obtain ⟨earlier,_,_⟩ := left.2.2.2.2.2 earlierIndex
    obtain ⟨otherEarlier,_,_⟩ := right.2.2.2.2.2 otherIndex
    have values := NativeGoldLinearPrefixFiber.coefficients program ctx otherContext world other work otherWork left.1 right.1
      left.2.1 right.2.1 left.2.2.1 right.2.2.1 earlierIndex j otherIndex otherJ earlier current otherEarlier otherCurrent same rfl less first fiber safe otherSafe
    have equal := raw_of_values earlier otherEarlier (values.resolve_right collisionSafe).symm
    have leftAt : work.compression.pairs[i]? = some earlier.entry.2 := by
      rw [Compression.pairs,List.getElem?_map]
      have actual := earlier.atEntry
      change work.compression.entries[i]? = some earlier.entry at actual
      rw [actual]
      rfl
    have rightAt : otherWork.compression.pairs[i]? = some otherEarlier.entry.2 := by
      rw [Compression.pairs,List.getElem?_map]
      have actual := otherEarlier.atEntry
      change otherWork.compression.entries[i]? = some otherEarlier.entry at actual
      rw [actual]
      rfl
    have atLeft := (List.getElem?_eq_some_iff.mp leftAt).choose_spec
    have atRight := (List.getElem?_eq_some_iff.mp rightAt).choose_spec
    simpa only [List.getElem_take] using atLeft.trans (equal.trans atRight.symm)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber
