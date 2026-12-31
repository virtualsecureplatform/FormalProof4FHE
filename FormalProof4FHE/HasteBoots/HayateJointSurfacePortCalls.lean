module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePort

@[expose] public section
/-! Compute the exact selector, writeback and normal return for every projected public wrapper. -/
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

def assigned (mem : Heap) (v : Datum) := replace mem (.localSlot 0) v

def second : BasicBlock :=
  ⟨2,[.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1],.ret⟩

def retired (mem : Heap) :=
  (List.range 8).reverse.foldl (fun a k => replace a (.localSlot (k+1)) .vacant) mem

theorem layout (s : Surface) :
    source (rootId s) 0 = some (first s) ∧ source (rootId s) 2 = some second ∧
    (first s).number = 0 ∧ (first s).exit = .call (operation s) 2 1 ∧
    (operation s).dest = .slot 0 609 ∧ s.id < count ∧
    paths (rootId s) = [] ∧ paths s.id = [] := by
  cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl⟩

theorem finished (h : Handler S) (cleanup : Dispose)
    (x : S) (mem : Heap) (v : Datum) (defined : v.present = some v) :
    block h cleanup i second (assigned mem v) x =
      some (none,retired (assigned mem v),x) := by
  cases v <;> first | contradiction | rfl

theorem ordinary (ok : children lib fuel depth s.id x mem xs = some (ans,y)) :
    ans.value.present = some ans.value ∧ ans.changes = [] := by
  cases depth with
  | zero => contradiction
  | succ d =>
    obtain ⟨post,frame⟩ := child_iff.mp ok
    have got := (reply_iff.mp frame.returned).1
    refine ⟨?_,no_changes frame.returned (layout s).2.2.2.2.2.2.2⟩
    cases e : ans.value <;> try rfl
    rw [e] at got
    generalize post (.localSlot 0) = v at got
    cases v <;> simp [Datum.present,value] at got

def verify (lib : Imports S) (fuel depth : Nat) (s : Surface) (n : Nat) (x : S) (mem : Heap) :=
  children lib fuel depth s.id x (initial s n mem) (forwarded s n)

theorem start (lib : Imports S) (fuel depth : Nat) (s : Surface) (n : Nat) (x : S) (mem : Heap) :
    block (handler lib fuel depth) lib.cleanup (rootId s) (first s) (initial s n mem) x =
      (verify lib fuel depth s n x mem).map fun r =>
        (some 2,assigned (initial s n mem) r.1.value,r.2) := by
  obtain ⟨_,_,num,exit,dest,top,_⟩ := layout s
  rw [block,stage,num,exit]
  simp only [Option.bind_eq_bind,Option.bind_some,call,invoke,prepared,handler,
    dispatch,implementation,of_body top,verify]
  cases h : children lib fuel depth s.id x (initial s n mem) (forwarded s n) with
  | none => rfl
  | some pair =>
    obtain ⟨ans,z⟩ := pair
    obtain ⟨defined,clean⟩ := ordinary h
    simp only [Option.bind_some,defined,clean,dest]
    rfl

theorem top (s : Surface) : rootId s < count := by cases s <;> decide

theorem returned (s : Surface) (n : Nat) (mem : Heap) (v : Datum) :
    reply (rootId s) mem (arguments s n) (retired (assigned (initial s n mem) v)) =
      some success ↔ v = success.value := by
  constructor
  · intro done
    exact present (reply_iff.mp done).1
  rintro rfl
  cases s <;> rfl

end Port

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
