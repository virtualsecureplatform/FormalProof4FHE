module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEntry

@[expose] public section
/-! Relate the range, first borrow width and live index to the prefix count at each relevant PC. -/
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

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

def rotFields (a : Call α) (mem : Heap) := ∃ root cfg, RotationData a root cfg mem

def rotKnown (a : Call α) (mem : Heap) :=
  rotFields a mem ∧ Word mem 87 (rotWidth a)

def rotCarry (a : Call α) : Fact := fun n mem =>
  rotKnown a mem ∧ mem (.localSlot 94) = StdLib.range n (rotCount a)

def rotRow (a : Call α) : Fact := fun n mem =>
  rotCarry a (n+1) mem ∧ mem (.localSlot 99) = .bits n

theorem rotFields.kept (entry : rotFields a mem) (h : Kept rotBase mem after) :
    rotFields a after := by
  obtain ⟨root,cfg,db⟩ := entry
  exact ⟨root,cfg,db.kept h⟩

theorem rotKnown.kept (entry : rotKnown a mem) (h : Kept rotFixed mem after) :
    rotKnown a after :=
  ⟨entry.1.kept (older h),word_kept h entry.2 (by decide)⟩

theorem rotCarry.kept (entry : rotCarry a n mem) (h : Kept rotState mem after) :
    rotCarry a n after :=
  ⟨entry.1.kept (older h),(h.slot_eq (by decide)).trans entry.2⟩

theorem rotRow.kept (entry : rotRow a n mem) (h : Kept rotBody mem after) :
    rotRow a n after :=
  ⟨entry.1.kept (older h),(h.slot_eq (by decide)).trans entry.2⟩

def rotRules (a : Call α) : Rules where
  carry := rotCarry a
  pause := fun _ _ => True
  block j n mem :=
    match j with
    | 81 => n = 0 ∧ rotFields a mem ∧ RowRef mem 89 (rotWidth a)
    | 83 => n = 0 ∧ rotKnown a mem
    | 84 => n = 0 ∧ rotKnown a mem ∧ mem (.localSlot 91) = StdLib.range 0 (rotCount a)
    | 86 => rotKnown a mem ∧ Advance 94 95 n (rotCount a) mem
    | 88 => rotCarry a (n+1) mem ∧ mem (.localSlot 95) = .data 169 (some 1) [.bits n]
    | 90 => rotRow a n mem ∧ RowRef mem 103 ((rotCols a).get n).len
    | 93 => rotRow a n mem
    | 98 => rotRow a n mem
    | 103 => rotRow a n mem ∧ RowRef mem 112 ((rotAcc a).get n).len
    | 107 => rotRow a n mem
    | 114 => rotRow a n mem
    | 119 => rotRow a n mem ∧ RowRef mem 120 ((borrows a).get n).len
    | 122 => rotRow a n mem
    | _ => False

def keyFields (a : Call α) (mem : Heap) := ∃ root, SwitchData a root mem

def keyKnown (a : Call α) (mem : Heap) :=
  keyFields a mem ∧ Word mem 93 (keyWidth a)

def keyCarry (a : Call α) : Fact := fun n mem =>
  keyKnown a mem ∧ mem (.localSlot 100) = StdLib.range n (keyCount a)

def keyRow (a : Call α) : Fact := fun n mem =>
  keyCarry a (n+1) mem ∧ mem (.localSlot 105) = .bits n

theorem keyFields.kept (entry : keyFields a mem) (h : Kept keyBase mem after) :
    keyFields a after := by
  obtain ⟨root,db⟩ := entry
  exact ⟨root,db.kept h⟩

theorem keyKnown.kept (entry : keyKnown a mem) (h : Kept keyFixed mem after) :
    keyKnown a after :=
  ⟨entry.1.kept (older h),word_kept h entry.2 (by decide)⟩

theorem keyCarry.kept (entry : keyCarry a n mem) (h : Kept keyState mem after) :
    keyCarry a n after :=
  ⟨entry.1.kept (older h),(h.slot_eq (by decide)).trans entry.2⟩

theorem keyRow.kept (entry : keyRow a n mem) (h : Kept keyBody mem after) :
    keyRow a n after :=
  ⟨entry.1.kept (older h),(h.slot_eq (by decide)).trans entry.2⟩

def keyRules (a : Call α) : Rules where
  carry := keyCarry a
  pause := keyRow a
  block j n mem :=
    match j with
    | 88 => n = 0 ∧ keyFields a mem ∧ RowRef mem 95 (keyWidth a)
    | 91 => n = 0 ∧ keyKnown a mem
    | 93 => n = 0 ∧ keyKnown a mem ∧ mem (.localSlot 97) = StdLib.range 0 (keyCount a)
    | 95 => keyKnown a mem ∧ Advance 100 101 n (keyCount a) mem
    | 97 => keyCarry a (n+1) mem ∧ mem (.localSlot 101) = .data 169 (some 1) [.bits n]
    | 129 => keyRow a n mem ∧ RowRef mem 131 ((keyCols a).get n).len
    | 133 => keyRow a n mem
    | 139 => keyRow a n mem
    | 144 => keyRow a n mem ∧ RowRef mem 139 ((keyBorrow a).get n).len
    | 149 => keyRow a n mem
    | _ => False

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
