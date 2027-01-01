module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgCanonical

@[expose] public section
/-! Transport the canonical request list through both frame entries without aliasing the transcript. -/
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
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}
variable {rows slots : List Datum} {cell cfg : Datum} {root : Root} {pcs : List Nat}

theorem CanonicalStorage.sent (storage : CanonicalStorage lib)
    (start : RowLive 24 ℓ tx origin) (call : Nested lib 24 29 76 origin after)
    (valid : ∀ m, Before lib 24 22 origin m → RequestVector 8 m) :
    RequestsReady after := by
  obtain ⟨mem,prior,send⟩ := call
  have main := storage.base.prefix_live start (by decide) (by decide) prior
  obtain ⟨n,rows,slice⟩ := storage.prepared start prior valid
  obtain ⟨middle,taken,xs,ops,kept,rfl,args⟩ := send.unpack (keep := [8]) (by decide +kernel)
  have next : middle (.localSlot 80) = txCell tx :=
    ops.extract (lo := 5) (len := 1) main.transcript (by decide +kernel)
      (fun _ pointer => by rw [←overwrite pointer]; rfl)
  have data := ops.slice (lo := 11) (dst := 83) (a := 46663) (b := 19642) (c := 533)
    (e := 46806) slice (by decide +kernel) rfl
  have le : n ≤ 32 := by
    obtain ⟨_,_,rfl,shape⟩ := rows
    exact shape.1
  refine ⟨2*tx+1,16,n,⟨(args 0 80 (by decide +kernel)).trans (congrArg (value push) next),
    (args 3 83 (by decide +kernel)).trans (congrArg (value push) data),by omega,le⟩,?_⟩
  exact rows.move ((mirror 76 taken xs _).trans
    (congrArg (value push) (kept.slot_eq List.mem_cons_self)))

theorem AtEntry.requests (entered : AtEntry lib pick entry 86 mem)
    (preflight : PreflightStorage lib) (storage : CanonicalStorage lib)
    (roleData : ∀ origin, AtEntry lib pick entry 24 origin → ∃ ℓ tx, RowLive 24 ℓ tx origin)
    (valid : ∀ origin, AtEntry lib pick entry 24 origin →
      ∀ m, Before lib 24 22 origin m → RequestVector 8 m) :
    RequestsReady mem := by
  obtain ⟨m,seen,nested⟩ := entered.one (i := 76) (j := 27) (by decide)
    (by simp [countCaller])
  obtain ⟨origin,frame,step⟩ := seen.one (i := 24) (j := 29) (by decide)
    (by simp [countCaller])
  obtain ⟨ℓ,tx,live⟩ := roleData origin frame
  exact preflight.requests (storage.sent live step (valid _ frame)) nested

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
