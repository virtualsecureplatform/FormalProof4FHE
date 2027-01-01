module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqLoan

@[expose] public section
/-! Read the copied index and actual request slice length at the while guard. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}

theorem RequestMethods.zero (live : RequestView origin tx ℓ size)
    (prior : Before lib 86 0 origin mem) (tr : Transition lib 86 0 mem after) :
    issueHead tx ℓ size after 32 := by
  have start : Walk lib 86 [] origin mem :=
    prior.walk (back := fun _ => none) (by decide +kernel) (by decide) (by decide)
  rw [start.finish] at tr
  rw [←iter_result tr rfl]
  exact ⟨0,⟨⟨live.transcript,live.requests,live.distinct,live.small⟩,rfl⟩,Nat.zero_le _,rfl⟩

theorem RequestMethods.copy (methods₀ : RequestMethods lib)
    (tr : Transition lib 86 1 mem after) (live : RequestIndex mem tx ℓ size j) :
    after (.localSlot 9) = .bits j := by
  obtain ⟨m,ops,saved⟩ := ImportAt.exit (keep := [9]) methods₀.length.imports
    methods₀.clean tr (by decide +kernel)
  rw [saved.slot_eq List.mem_cons_self]
  exact ops.extract (lo := 2) (len := 1) live.index (by decide +kernel)
    (fun _ cell => by rw [←overwrite cell]; rfl)

theorem RequestMethods.size_read (methods₀ : RequestMethods lib)
    (tr : Transition lib 86 1 mem after) (live : RequestView mem tx ℓ size) :
    after (.localSlot 10) = .bits size := by
  obtain ⟨_,_,_,ops,_,sent,read⟩ := methods₀.length.provides.arguments (keep := []) tr
    (d := 10) (fn := 1335) (by decide +kernel) (by decide +kernel)
  have ptr := ops.slice (dst := 11) (lo := 5) (a := 29056) (b := 19642) (c := 533)
    (e := 66669) live.requests (by decide +kernel) rfl
  have arg := (sent 0 11 rfl).trans (congrArg some ptr)
  unfold issueLength at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,Option.some.injEq,Datum.pointer.injEq] at arg
  obtain ⟨_,eq⟩ := arg
  cases eq
  rw [ite_eq_left (show size < 2^64 from lt_of_le_of_lt live.small (by decide))] at read
  exact (Option.some.inj read).symm

theorem RequestMethods.test (methods₀ : RequestMethods lib)
    (tr : Transition lib 86 1 mem after) (live : issueHead tx ℓ size mem r) :
    issueTest tx ℓ size after r := by
  obtain ⟨j,ok,le,budget⟩ := live
  have keep := shield_transition tr (methods₀.localSlots 1 rfl) methods₀.clean
    (no_loans (by decide +kernel)) (by decide +kernel)
  exact ⟨j,ok.held (row_kept keep.kept),le,budget,methods₀.copy tr ok,
    methods₀.size_read tr ok.toRequestView⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
