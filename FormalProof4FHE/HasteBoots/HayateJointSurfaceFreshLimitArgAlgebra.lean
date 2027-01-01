module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitArgRelay

@[expose] public section
/-! Use the actual submitted row and transcript owners at every request issuance. -/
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
variable {a₂ : Addr} {mid : Heap} {out : Datum} {srcTag dstTag fn : Nat}
    {cols : List Datum} {payload : Datum} {sourceRows : List Datum}
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustCalls (Value)
open WhirProofBytes (Vec Index)
open Loop.Wiring.Prelude (Radix Other)
open Erasure (Base)
open Logged (Router)
variable {obj : Setup → Bool → Value α} {setup : Setup} {world : World}
    {device : Imports (Base T)} {table : Router α T}
    {packet : Datum} {data : Bool → Vec (Vec Index)} {radix : Radix} {other : Other}

theorem AtEntry.algebra_live (actions : ActionSource table obj setup world device)
    (start₀ : Started input)
    (info : RowInputs (monitored table obj setup world device) input packet data k radix other)
    (entry₀ : AtEntry (monitored table obj setup world device) (decode table point) input
      24 mem) :
    ∃ ℓ tx, RowLive 24 ℓ tx mem := by
  obtain ⟨_,_,_,_,_,_,reached,rfl⟩ := entry₀
  obtain ⟨_,_,_,ℓ,tx,live,_⟩ :=
    (actions.row_flow start₀ info reached).algebra (by decide)
  exact ⟨ℓ,tx,live⟩

structure RegistryStorage (lib : Imports S) : Prop where
  stack : StackStorage lib
  map : MapStorage lib
  canonical : CanonicalStorage lib
  preflight : PreflightStorage lib

theorem RegistryStorage.ready (storage : RegistryStorage lib)
    (roleData : ∀ origin, AtEntry lib pick entry 24 origin → ∃ ℓ tx, RowLive 24 ℓ tx origin)
    (registered : ∀ origin, AtEntry lib pick entry 22 origin → RegisteredRequests 5 origin)
    (entered : AtEntry lib pick entry 86 mem) : RequestsReady mem := by
  refine entered.requests storage.preflight storage.canonical roleData ?_
  intro origin here t prior
  obtain ⟨m,seen,nested⟩ := here.one (i := 22) (j := 34) (by decide)
    (by simp [countCaller])
  exact storage.map.vector (storage.stack.relay (registered _ seen) nested) prior

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
