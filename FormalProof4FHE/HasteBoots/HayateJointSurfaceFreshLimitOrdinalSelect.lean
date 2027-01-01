module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitOrdinalLive

@[expose] public section
/-! Identify the borrowed source_slots field of the indexed request from the executed loads. -/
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

def requestAt (ℓ size j : Nat) : Addr :=
  .element (.slice (.root (.allocation ℓ)) size) j

def slotsAt (ℓ size j : Nat) : Addr :=
  .field (requestAt ℓ size j) (.adt 310 none) 1

theorem request_point (ops : Locals 86 7 mem after)
    (addr : mem (.localSlot 4) = .pointer (.root (.allocation ℓ)) (some size)) :
    ∃ j, after (.localSlot 20) = .pointer (slotsAt ℓ size j) none := by
  have first : ∃ j, after (.localSlot 12) = .pointer (requestAt ℓ size j) none := by
    obtain ⟨raw,pc,run⟩ := ops
    have live : (source 86 7).bind (fun x => localSteps (x.body.take 1) mem) ≠ none := by
      obtain ⟨_,head,_⟩ := Loop.Wiring.Scratch.splitSteps (n := 1) run
      rw [pc,Option.bind_some,head]
      exact Option.some_ne_none _
    cases pos : mem (.localSlot 13) <;> rw [←overwrite addr,←overwrite pos] at live <;>
      try exact (live rfl).elim
    rename_i j
    obtain ⟨m,head,tail⟩ := Loop.Wiring.Scratch.splitSteps (n := 1) run
    have kept : (source 86 7).any (fun z => (z.body.drop 1).all
        (Loop.Wiring.Scratch.operation [12])) = true := by decide +kernel
    rw [pc,Option.any_some] at kept
    refine ⟨j,((Loop.Wiring.Scratch.locals_kept tail kept).slot_eq List.mem_cons_self).trans ?_⟩
    have read : ((source 86 7).bind (fun z => localSteps (z.body.take 1) mem)).map
        (fun t => t (.localSlot 12)) = some (.pointer (requestAt ℓ size j) none) := by
      rw [←overwrite addr,←overwrite pos]
      rfl
    rw [pc,Option.bind_some,head,Option.map_some,Option.some.injEq] at read
    exact read
  obtain ⟨j,ref⟩ := first
  refine ⟨j,?_⟩
  obtain ⟨raw,pc,run⟩ := ops
  obtain ⟨m,_,steps⟩ := Loop.Wiring.Scratch.splitSteps (n := 9) run
  have kept : (source 86 7).any (fun z => (z.body.drop 9).all
      (Loop.Wiring.Scratch.operation [12])) = true := by decide +kernel
  rw [pc,Option.any_some] at kept
  have ready := ((Loop.Wiring.Scratch.locals_kept steps kept).slot_eq List.mem_cons_self).symm.trans ref
  have test : (source 86 7).bind (fun z => localSteps (z.body.drop 9) m) = some after := by
    rw [pc,Option.bind_some,steps]
  have result : ((source 86 7).bind (fun z => localSteps (z.body.drop 9) m)).map
      (fun t => t (.localSlot 20)) = some (.pointer (slotsAt ℓ size j) none) := by
    rw [←overwrite ready]
    rfl
  rw [test,Option.map_some,Option.some.injEq] at result
  exact result


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
