module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsViewLength

@[expose] public section
/-! Identify the embedded proof, configuration, and slice sent to the key wrapper. -/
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
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

def embeddedKey (ty f : Nat) (a : Addr) := a.field (.adt ty none) f

theorem key_sent {ty f d₁ d₂ d₃ : Nat}
    (sent : Sends i j handoffs.id mem after)
    (setup : mem (.localSlot d₁) = .pointer (switchAddress a₀) none)
    (slice : GateSlice k mem d₂) (proof : mem (.localSlot 4) = .pointer a₁ none)
    (safe : keeps [] i j = true)
    (beforeCall : (source i j).any (fun b => b.body.all (operation [d₁,d₂])) = true)
    (key : carries i j 2 d₁ = true) (gates : carries i j 3 d₂ = true)
    (payload : carries i j 6 d₃ = true) (apart : Parents.apart i j 4 2 4 d₃ = true)
    (toProof : ∀ m : Heap, m (.localSlot 4) = .pointer a₁ none →
      readPart i j 4 2 d₃ m = some (.pointer (embeddedKey ty f a₁) none)) :
    PassKey handoffs.id k mem after (switchAddress a₀) (embeddedKey ty f a₁) := by
  obtain ⟨mid,t,ys,body,kept,out,args⟩ := sent.unpack safe
  obtain ⟨addr,ptr⟩ := slice
  have ready := body.kept beforeCall
  have input := (ready.slot_eq (d := d₁) (by simp)).trans setup
  have data := (ready.slot_eq (d := d₂) (by simp)).trans ptr
  have last := body.extract proof apart toProof
  exact ⟨⟨t,ys,kept,out⟩,(args _ _ key).trans (congrArg (value push) input),
    ⟨migrate push addr,(args _ _ gates).trans (congrArg (value push) data)⟩,
    (args _ _ payload).trans (congrArg (value push) last)⟩

theorem PassKey.final {ty f : Nat}
    (sent : PassKey handoffs.id k mem after (switchAddress a₀) (embeddedKey ty f (rotation s ℓ)))
    (cfg : Configuration mem a₀) (cell : mem (.allocation ℓ) = packet)
    (fixed : value push packet = packet)
    (shape : embeddedKey ty f (rotation s ℓ) = switching s ℓ) :
    Switched packet s k after := by
  have hold := cfg.enter sent.storage
  have loc := sent.payload
  rw [shape,switching_push] at loc
  exact ⟨⟨2*ℓ+1,(sent.storage.cell cell).trans fixed,loc⟩,sent.gates,_,sent.setup,
    hold.outside,hold.switching⟩

theorem Configuration.kept (cfg : Configuration mem a₀) (saved : Wiring.Kept keep mem after) :
    Configuration after a₀ :=
  ⟨cfg.outside,(saved.load (a₀ := rotationConfig a₀) cfg.outside).trans cfg.main,
    (saved.load (a₀ := switchingConfig (switchAddress a₀)) cfg.outside).trans cfg.switching⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
