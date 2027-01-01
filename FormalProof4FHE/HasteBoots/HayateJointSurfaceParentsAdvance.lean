module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsKeys

@[expose] public section
/-! Propagate a stable proof allocation and both configurations through nested calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate

def PrefixSurface (s : Surface) := s = .nand17 ∨ s = .wired17

theorem Pass.referenced (copy : Pass i mem after a₀ a₁) (fixed : value push packet = packet)
    (cell : mem (.allocation ℓ) = packet) (path : Nat → Addr)
    (loc : migrate push a₁ = path (2*ℓ+1)) :
    Refers packet path after (after (.localSlot 4)) :=
  ⟨2*ℓ+1,(copy.storage.cell cell).trans fixed,by rw [copy.payload,loc]⟩

theorem InputKey.wired (input : InputKey packet atCell mem)
    (ok : Nested lib wired.id 14 v17.id mem after)
    (safe : Foreign lib) (fixed : value push packet = packet) :
    InputKey packet (versioned .wired17) after := by
  obtain ⟨⟨a,key,cfg⟩,ℓ,cell,ptr⟩ := input
  have sent := ok.wired safe key ptr
  exact ⟨⟨_,sent.setup,cfg.enter sent.storage⟩,sent.referenced fixed cell _ rfl⟩

theorem InputKey.v17 (input : InputKey packet (versioned s) mem)
    (ok : Nested lib v17.id 12 general.id mem after)
    (safe : Foreign lib) (fixed : value push packet = packet) :
    InputKey packet (versioned s) after := by
  obtain ⟨⟨a,key,cfg⟩,ℓ,cell,ptr⟩ := input
  have sent := ok.v17 safe key ptr
  exact ⟨⟨_,sent.setup,cfg.enter sent.storage⟩,sent.referenced fixed cell _ (versioned_push s ℓ)⟩

theorem InputKey.direct (input : InputKey packet atCell mem)
    (ok : Nested lib v16.id 51 direct.id mem after)
    (safe : Foreign lib) (fixed : value push packet = packet) :
    Main packet .direct16 after := by
  obtain ⟨⟨a,key,cfg⟩,ℓ,cell,ptr⟩ := input
  have sent := ok.v16 safe key ptr
  exact ⟨⟨_,sent.setup,cfg.enter sent.storage⟩,sent.referenced fixed cell _ rfl⟩

theorem InputKey.batch (input : InputKey packet atCell mem)
    (ok : Nested lib batch16.id 51 fused.id mem after) (gates : GateSlice k mem 3)
    (safe : Foreign lib) (fixed : value push packet = packet) :
    Main packet .batch16 after ∧ GateSlice k after 3 := by
  obtain ⟨⟨a,key,cfg⟩,ℓ,cell,ptr⟩ := input
  obtain ⟨sent,bounds⟩ := ok.batch16 safe key ptr gates
  exact ⟨⟨⟨_,sent.setup,cfg.enter sent.storage⟩,sent.referenced fixed cell _ rfl⟩,bounds⟩

theorem InputKey.general (input : InputKey packet (versioned s) mem) (variant : PrefixSurface s)
    (ok : Nested lib general.id 51 prefixed.id mem after)
    (safe : Foreign lib) (fixed : value push packet = packet) :
    Main packet s after := by
  obtain ⟨⟨a,key,cfg⟩,ℓ,cell,ptr⟩ := input
  have sent := ok.general safe key ptr
  exact ⟨⟨_,sent.setup,cfg.enter sent.storage⟩,sent.referenced fixed cell _
    (by rcases variant with rfl | rfl <;> rfl)⟩

theorem Switched.handoffs (input : Switched packet s k mem)
    (ok : Nested lib handoffs.id 0 keyBatch.id mem after)
    (fixed : value push packet = packet) : Switched packet s k after := by
  obtain ⟨⟨ℓ,cell,ptr⟩,bounds,a,key,out,load⟩ := input
  have sent := ok.handoffs key bounds ptr
  exact ⟨⟨2*ℓ+1,(sent.storage.cell cell).trans fixed,sent.payload.trans
    (congrArg (fun a => Datum.pointer a none) (switching_push s ℓ))⟩,
    sent.gates,_,sent.setup,outer_push _,sent.storage.load (a₀ := switchingConfig a) out load⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
