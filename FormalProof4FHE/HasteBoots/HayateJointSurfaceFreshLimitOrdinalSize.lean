module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitOrdinalSelect

@[expose] public section
/-! Use the actual source_slots dereference to count only a submitted row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}

theorem RequestCell.source_count (table : RequestCell (.allocation ℓ) size mem)
    (loaded : (slotsAt ℓ size j).load mem = some (.vector slots)) :
    slots.length ≤ 32 := by
  obtain ⟨rows,held,rfl,shape⟩ := table
  simp only [slotsAt,requestAt,Addr.load,held,Datum.present,Datum.elements,
    Option.bind_eq_bind,Option.bind_some,ite_eq_left (le_refl _),List.take_length] at loaded
  cases pos : rows[j]? with
  | none => rw [pos] at loaded; contradiction
  | some r =>
    have member := List.mem_of_getElem? pos
    obtain ⟨_,result,small⟩ := shape.2 r member
    unfold requestWidth at result
    split at result <;> try contradiction
    cases result
    rw [pos] at loaded
    cases loaded
    exact small

theorem request_slots (reader : ReadOnlyAt lib 86 7 derefVec)
    (tr : Transition lib 86 7 mem after) (table : RequestTable mem tx ℓ size) :
    SliceCount 19 after := by
  obtain ⟨mid,ev,step⟩ := pure_step (d := 19) (fn := 865) tr reader (by decide +kernel)
  obtain ⟨j,ref⟩ := request_point step.ops table.requests
  obtain ⟨slots,loaded,answer⟩ := vector_argument step.answer
    ((step.moved 0 20 (by decide +kernel)).trans (congrArg some ref))
  have storage := table.stored.preserved ((step.saved [] (by decide +kernel)).allocations ℓ)
  exact ⟨_,_,step.stored.trans answer,storage.source_count loaded⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
