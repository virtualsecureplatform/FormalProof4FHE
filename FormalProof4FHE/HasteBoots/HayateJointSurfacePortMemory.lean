module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortReturn
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStatics

@[expose] public section
/-! Dereference the public arguments before and after both frame entries, preserving complete array lengths and nested borrowed storage. -/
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
open HayateRustUllbcRelocate (value push)
namespace Port
open HayateRustUllbcMirror (Mirror target)
open HayateRustUllbcRelocate (pop value_inverse pop_push)

/-- Read a shared reference, including any slice bounds. -/
def load (mem : Heap) (v : Datum) : Option Datum := do
  (← v.target).load mem

def get (mem : Heap) (k : Nat) := load mem (mem (.localSlot (k+1)))

theorem relocate (h : Mirror mem after) (v : Datum) :
    load after (value push v) = (load mem v).map (value push) := by
  rw [load,HayateRustUllbcMirror.target,load]
  cases v.target with
  | none => rfl
  | some a => exact h.load a

theorem stored (h : mem (.allocation k) = v) (defn : v.present = some v) :
    load mem (pointer k) = some v := by
  change (mem (.allocation k)).present = _
  rw [h,defn]

theorem slice (h : mem (.allocation k) = .array xs) (num : n = xs.length) :
    load mem (pointer k (some n)) = some (.array xs) := by
  simp [load,pointer,Datum.target,Address.load,h,Datum.present,Datum.elements,num]

theorem injective : _root_.Function.Injective (value push) := by
  intro a b h
  rw [←value_inverse push pop pop_push a,←value_inverse push pop pop_push b,h]

def entered (s : Surface) (n : Nat) (mem : Heap) :=
  enter s.id (initial s n mem) (forwarded s n)

theorem first_read (s : Surface) (n : Nat) (mem : Heap)
    (atArg : (arguments s n)[k]? = some v) :
    get (initial s n mem) k = (load mem v).map (value push) := by
  have len : (arguments s n).length = (sourceBody (rootId s)).arity := (arity s).1.symm
  rw [get,initial,arg len atArg,relocate (mirror _ _ _)]

theorem second_read (s : Surface) (n : Nat) (mem : Heap)
    (atArg : (arguments s n)[k]? = some v) :
    get (entered s n mem) k = ((load mem v).map (value push)).map (value push) := by
  have len : (forwarded s n).length = (sourceBody s.id).arity := (arity s).2.symm
  have next : (forwarded s n)[k]? = some (value push v) := by
    rw [←rebased,List.getElem?_map,atArg]
    rfl
  rw [get,entered,arg len next,relocate (mirror _ _ _),initial,relocate (mirror _ _ _)]

/-- Read the same argument in the wrapper and callee, then undo only
the relocations introduced by the corresponding frame entries. -/
def outer (mem : Heap) (k : Nat) := (get mem k).map (value pop)
def inner (mem : Heap) (k : Nat) := ((outer mem k).map (value pop))

theorem reflected (s : Surface) (n : Nat) (mem : Heap)
    (atArg : (arguments s n)[k]? = some v) :
    outer (initial s n mem) k = load mem v ∧ inner (entered s n mem) k = load mem v := by
  rw [outer,inner,outer,first_read s n mem atArg,second_read s n mem atArg]
  cases load mem v <;> simp [value_inverse push pop pop_push]

theorem loaded (s : Surface) (n : Nat) (mem : Heap)
    (atArg : (arguments s n)[k]? = some v) (read : load mem v = some val) :
    get (initial s n mem) k = some (value push val) ∧
      get (entered s n mem) k = some (value push (value push val)) := by
  rw [first_read s n mem atArg,second_read s n mem atArg,read]
  exact ⟨rfl,rfl⟩

/-- Relocations also preserve the targets of the nested slice fields
inside public statements. -/
theorem backing (s : Surface) (n : Nat) (mem : Heap) (v : Datum) :
    (load (initial s n mem) (value push v)).map (value pop) = load mem v ∧
    ((load (entered s n mem) (value push (value push v))).map (value pop)).map (value pop) =
      load mem v := by
  rw [entered,initial,relocate (mirror s.id _ _),relocate (mirror (rootId s) _ _)]
  cases load mem v <;> simp [value_inverse push pop pop_push]

end Port

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
