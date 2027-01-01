module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopConsumption

@[expose] public section
/-! Validate the slice and the closure operands, including the short-circuit iterator writeback. -/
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

open HayateRustCalls (Value)
variable {data : Value α} {fn : Nat} {rows : List (List Datum)}

variable {it tag w : Nat} {cap : Addr}

def closure (it tag : Nat) (cap : Addr) : List Datum :=
  [.pointer (.root (.localSlot it)) none,.data tag none [.pointer cap none]]

theorem Matrix.capture (mat : Matrix mem a₀ data)
    (wired : Wired i j mem (closure it tag cap) (it :: keep))
    (got : mem (.localSlot it) = StdLib.iterator a₀ data.len 0)
    (num : tag + 181 = fn) (bound : StdLib.bound (taken i j mem) cap fn = some w) :
    StdLib.Captured (taken i j mem) (closure it tag cap) fn data w := by
  obtain ⟨rows,read,widths⟩ := (mat.kept wired.saved).slice
  refine ⟨.root (.localSlot it),a₀,cap,tag,rows,rfl,num,?_,read,widths,bound⟩
  rw [Addr.load,wired.saved.slot_eq List.mem_cons_self,got]
  rfl

theorem Transfer.inspect (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (kind : StdLib.apply fn = StdLib.inspect fn)
    (wired : Wired i j mem (closure it tag cap) (it :: keep))
    (mat : Matrix mem a₀ data) (got : mem (.localSlot it) = StdLib.iterator a₀ data.len 0)
    (num : tag + 181 = fn) (bound : StdLib.bound (taken i j mem) cap fn = some w)
    (iter : it ∉ keep) (slot : d ∉ keep) :
    Kept keep mem after ∧ after (.localSlot d) = .bits (mismatch data w) := by
  obtain ⟨r,out,invoke,writes,put⟩ := tr.reply pc label wired
  obtain ⟨rows,read,widths⟩ := (mat.kept wired.saved).slice
  have atIt : (Addr.root (.localSlot it)).load (taken i j mem) =
      some (StdLib.iterator a₀ data.len 0) := by
    rw [Addr.load,wired.saved.slot_eq List.mem_cons_self,got]
    rfl
  have output := StdLib.Captured.boolean (mat.capture wired got num bound) (ans := r)
    (by rw [←kind];exact invoke)
  have eq : r = StdLib.checkedRows a₀ data.len w (StdLib.sizes data) := by
    simp only [kind,closure,StdLib.inspect,num,ne_eq,not_true_eq_false,ite_false,
      atIt,StdLib.iterator,Option.bind_eq_bind,Option.bind_some,read,widths,bound,pure,
      Option.some.injEq] at invoke
    exact invoke.symm
  let endPos := min data.len (((StdLib.sizes data).findIdx (fun j => j != w)) + 1)
  have changed : replace (taken i j mem) (.localSlot it) (StdLib.iterator a₀ data.len endPos)
      = out := by
    rw [eq] at writes
    exact Option.some.inj writes
  rw [put,output,←changed]
  exact ⟨(wired.saved.forget (fun _ k => List.mem_cons_of_mem _ k) _ iter).write _ slot,
    root_eq ..⟩

theorem Wired.captured (wired : Wired i j p.mem xs keep)
    (ok : p.Valid h cleanup i) (loc : p.number = j) (ev : p.event = some receipt)
    (ready : StdLib.Captured (taken i j p.mem) xs fn data w) :
    StdLib.Captured receipt.taken receipt.request.values fn data w := by
  have call := ok.called
  rw [ev] at call
  obtain ⟨⟨_,_,kind⟩,inv⟩ := call.visible
  have arg := wired.args_eq
  subst j
  simp only [front,ok.hit,Option.bind_eq_bind,Option.bind_some,kind,ok.localRun,
    inv.prepared,pure,Option.some.injEq,Prod.mk.injEq] at arg
  rw [arg.1,arg.2]
  exact ready

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
