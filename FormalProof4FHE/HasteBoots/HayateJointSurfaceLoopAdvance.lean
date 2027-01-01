module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopRangeStart

@[expose] public section
/-! Recover the exact live offset and reference update at each successful range step. -/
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

variable {it opt : Nat}

def Advance (it opt j n : Nat) (mem : Heap) :=
  mem (.localSlot opt) = .data 169 (some 0) [] ∨
  (mem (.localSlot opt) = .data 169 (some 1) [.bits j] ∧
    mem (.localSlot it) = StdLib.range (j+1) n)

theorem range_arguments (wired : Wired i j p.mem [.pointer (.root (.localSlot it)) none] (it :: keep))
    (valid : p.Valid h cleanup i) (loc : p.number = j) (ev : p.event = some receipt)
    (slot : p.mem (.localSlot it) = StdLib.range k n) :
    StdLib.InRange receipt.taken receipt.request.values k n := by
  obtain ⟨args,live⟩ := wired.live valid loc ev
  refine ⟨.root (.localSlot it),args,?_⟩
  rw [Addr.load,live.slot_eq List.mem_cons_self,slot]
  rfl

theorem Hop.increment (tr : Hop i j dst mem after)
    (pc : producer i j = some (opt,158)) (label : StdLib.site i j = some 158)
    (wired : Wired i j mem [.pointer (.root (.localSlot it)) none] (it :: keep))
    (range : mem (.localSlot it) = StdLib.range k n) (iterFree : it ∉ keep)
    (optFree : opt ∉ keep) (different : it ≠ opt) :
    Kept keep mem after ∧ Advance it opt k n after := by
  obtain ⟨r,out,invoke,writes,placed⟩ := tr.transfer.reply pc label wired
  have read : (Addr.root (.localSlot it)).load (taken i j mem) = some (StdLib.range k n) := by
    rw [Addr.load,wired.saved.slot_eq List.mem_cons_self,range]
    rfl
  change StdLib.advance (taken i j mem) [.pointer (.root (.localSlot it)) none] = some r at invoke
  simp only [StdLib.advance,read,StdLib.range,Option.bind_eq_bind,Option.bind_some,pure,
    Option.some.injEq] at invoke
  subst r
  have keepMem : Kept keep mem (taken i j mem) :=
    wired.saved.thin (fun _ hx => List.mem_cons_of_mem _ hx)
  by_cases active : k < n
  · rw [StdLib.next,ite_eq_left active] at writes placed
    have eq : replace (taken i j mem) (.localSlot it) (StdLib.range (k+1) n) =
        out := Option.some.inj writes
    rw [placed,←eq]
    refine ⟨(keepMem.write _ iterFree).write _ optFree,Or.inr ⟨root_eq ..,?_⟩⟩
    exact (away (by simp [different])).trans (root_eq ..)
  rw [StdLib.next,ite_eq_right active] at writes placed
  have eq : taken i j mem = out := Option.some.inj writes
  rw [placed,←eq]
  exact ⟨keepMem.write _ optFree,Or.inl (root_eq ..)⟩

theorem Hop.continue_rotation (tr : Hop fused.id 86 88 mem after)
    (state : Advance 94 95 k n mem) :
    Kept rotFixed mem after ∧ after (.localSlot 95) = .data 169 (some 1) [.bits k] ∧
      after (.localSlot 94) = StdLib.range (k+1) n := by
  rcases state with empty | ⟨someRow,next⟩
  · exact (tr.rotation_exit empty).elim
  have h := tr.guarded rotOpt_ok (by decide)
  exact ⟨h.thin (fun _ p => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p)),
    (h.slot_eq (by decide)).trans someRow,(h.slot_eq (by decide)).trans next⟩

theorem Hop.continue_key (tr : Hop keyBatch.id 95 97 mem after)
    (state : Advance 100 101 k n mem) :
    Kept keyFixed mem after ∧ after (.localSlot 101) = .data 169 (some 1) [.bits k] ∧
      after (.localSlot 100) = StdLib.range (k+1) n := by
  rcases state with empty | ⟨someRow,next⟩
  · exact (tr.key_exit empty).elim
  have h := tr.guarded keyOpt_ok (by decide)
  exact ⟨h.thin (fun _ p => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p)),
    (h.slot_eq (by decide)).trans someRow,(h.slot_eq (by decide)).trans next⟩

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
