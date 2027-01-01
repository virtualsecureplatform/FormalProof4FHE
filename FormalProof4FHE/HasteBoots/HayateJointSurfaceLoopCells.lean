module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSelected

@[expose] public section
/-! Separate the stored submission from local preflight scalars. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Prelude
abbrev Cell := Heap → Datum → Prop
variable {Q : Cell} {left : Bool} {root cfg : Addr}
open HayateRustVerifiers (role gates packet)
open Scratch (RotationData SwitchData Protected)
open HayateRustCalls (Value)

/-- The predicate for the live packet is independent of the scalar
slots. It can track a full Rust allocation across nested calls. -/
structure Rotation (Q : Cell) (k : Nat) (mem : Heap) : Prop where
  proof : Q mem (mem (.localSlot 4))
  count : mem (.localSlot 11) = .bits k
  digits : mem (.localSlot 68) = .bits 8
  config : ∃ cfg, mem (.localSlot 57) = .pointer cfg none ∧ Outer cfg ∧
    (ring cfg).load mem = some (.bits 1024)

structure Prefix (Q : Cell) (mem : Heap) : Prop where
  proof : Q mem (mem (.localSlot 4))
  digits : mem (.localSlot 48) = .bits 8
  config : ∃ cfg, mem (.localSlot 37) = .pointer cfg none ∧ Outer cfg ∧
    (ring cfg).load mem = some (.bits 1024)

structure Switch (Q : Cell) (k : Nat) (mem : Heap) : Prop where
  proof : Q mem (mem (.localSlot 7))
  count : mem (.localSlot 8) = .bits k
  digits : mem (.localSlot 47) = .bits 13

def Enters (Q : Cell) (k i : Nat) (ps : List (Passage S)) :=
  (i = fused.id → ∀ n mem, At fused.id ps 79 n mem → Rotation Q k mem) ∧
  (i = prefixed.id → ∀ n mem, At prefixed.id ps 89 n mem → Prefix Q mem) ∧
  (i = keyBatch.id → ∀ n mem, At keyBatch.id ps 84 n mem → Switch Q k mem)

theorem main_count (which : role left s.kind = fused.id)
    (count : gates left s.kind a = k) : Scratch.rotCount a = k := by
  cases s <;> cases left <;> first | contradiction | exact count

theorem key_count (which : role left s.kind = keyBatch.id)
    (count : gates left s.kind a = k) : Scratch.keyCount a = k := by
  cases s <;> cases left <;> first | contradiction | exact count

/-- The only packet-specific interface is projection from a live
reference. No row predicate on a later iteration is required. -/
structure FieldsAt (Q : Cell) (i : Nat) (a : Call α) : Prop where
  rotation : i = fused.id → ∀ mem ptr, Q mem ptr → ∃ base, ptr = .pointer base none ∧
    Matrix mem (.field base (.adt 45 none) 1) ((a.arg 3).get 1) ∧
    Matrix mem (.field base (.adt 45 none) 3) ((a.arg 3).get 3) ∧
    Matrix mem (borrowAddress 45 5 base) (((a.arg 3).get 5).get 0)
  prefixFields : i = prefixed.id → ∀ mem ptr, Q mem ptr → ∃ base, ptr = .pointer base none ∧
    Matrix mem (columns base) ((a.arg 3).get 2) ∧ Matrix mem (finalAcc base) ((a.arg 3).get 3) ∧
    Matrix mem (prefixBorrow base) (((a.arg 3).get 5).get 0)
  switch : i = keyBatch.id → ∀ mem ptr, Q mem ptr → ∃ base, ptr = .pointer base none ∧
    Matrix mem (.field base (.adt 189 none) 0) ((a.arg 6).get 0) ∧
    Matrix mem (borrowAddress 189 3 base) (((a.arg 6).get 3).get 0)

theorem Enters.start (input : Enters Q k (role left s.kind) ps)
    (fields : FieldsAt Q (role left s.kind) a)
    (count : gates left s.kind a = k) : StartData (role left s.kind) a ps := by
  refine ⟨?_,?_,?_⟩
  · intro which n mem atPc
    have live := input.1 which n mem atPc
    obtain ⟨root,ptr,co,acc,br⟩ := fields.rotation which _ _ live.proof
    obtain ⟨cfg,slot,out,ring⟩ := live.config
    exact ⟨root,cfg,ptr,by rw [main_count which count,live.count],slot,
      ⟨live.digits,by decide⟩,out,ring,co,acc,br⟩
  · intro which n mem atPc
    have live := input.2.1 which n mem atPc
    obtain ⟨root,ptr,co,acc,br⟩ := fields.prefixFields which _ _ live.proof
    obtain ⟨cfg,slot,out,ring⟩ := live.config
    exact ⟨root,cfg,ptr,slot,live.digits,out,ring,co,acc,br⟩
  intro which n mem atPc
  have live := input.2.2 which n mem atPc
  obtain ⟨root,ptr,co,br⟩ := fields.switch which _ _ live.proof
  exact ⟨root,ptr,by rw [key_count which count,live.count],⟨live.digits,by decide⟩,co,br⟩

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
