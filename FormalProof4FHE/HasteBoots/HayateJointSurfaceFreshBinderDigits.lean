module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBinderSlice

@[expose] public section
/-! Compute the direct input binder's digit count and slice length from their installed Rust methods. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {l : Nat}
theorem binder_digits (step : Transition lib 58 8 mem after)
    (std : PreludeMethods lib radix other) (setup : BinderSetup 3 mem) :
    after (.localSlot 20) = okValue 587 (.bits 13) := by
  obtain ⟨a,ref,outer,load⟩ := setup
  have args : Wired 58 8 mem [.pointer (switchingConfig a) none] [] := by
    rw [←overwrite ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact radix.switching _ (step.receiver (d := 20) (fn := 947) std (by decide +kernel) (by decide +kernel) (by decide) args
    ((args.saved.load (a₀ := switchingConfig a) outer).trans load))

theorem binder_branch (step : Transition lib 58 12 mem after)
    (arg : mem (.localSlot 20) = okValue 587 (.bits 13)) :
    after (.localSlot 19) = okValue 586 (.bits 13) := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem binder_read (step : Transition lib 58 15 mem after)
    (arg : mem (.localSlot 19) = okValue 586 (.bits 13)) :
    after (.localSlot 18) = .bits 13 := by
  apply step.observed
  intro x fuel depth
  rw [←overwrite arg]
  rfl

theorem binder_len (step : Transition lib 58 17 mem after)
    (std : PreludeMethods lib radix other) (loan : BinderSlice 7 n mem) :
    after (.localSlot 27) = .bits n := by
  obtain ⟨p,ref⟩ := loan
  obtain ⟨q,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨e,event,name,result,_,slot⟩ :=
    Loop.produced (d := 27) (fn := 291) (j := 17) rfl valid here
  obtain ⟨m,sent⟩ := prepared_at valid here event
  have loan : m (.localSlot 28) = .pointer p (some n) :=
    sent.ops.slice (lo := 4) (a := 53440) (b := 7055) (c := 533) (e := 28967) ref rfl rfl
  have arg := (sent.moved 0 28 rfl).trans (congrArg some loan)
  have read : Loop.Wiring.Prelude.sliceLength e.request.values = some e.answer.value :=
    std.value _ _ _ _ _ _ _ _ rfl name result
  rw [slot]
  cases h : e.request.values with
  | nil => rw [h] at arg;contradiction
  | cons x tail =>
    rw [h] at arg read
    obtain rfl := Option.some.inj arg
    cases tail
    · exact (Option.some.inj read).symm
    contradiction

theorem binder_signal (row : mem (.localSlot 27) = .bits n) (digits : mem (.localSlot 18) = .bits 13) :
    signal 58 21 26 mem = some (unequal n 14) := by
  rw [←overwrite row,←overwrite digits]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
