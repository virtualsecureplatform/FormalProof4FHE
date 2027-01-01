module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPrefix

@[expose] public section
/-! Relate verified preflight arguments to their results and outgoing memories. -/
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

/-- An actual finite returning execution with the selected import semantics. -/
structure Trace (i : Nat) (ps : List (Passage S)) : Prop where
  top : i < count
  ran : ∃ (lib : Imports S), ∃ fuel depth post y mem x, StdLib.Realizes lib ∧
    Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps

/-- State seen at entry to a specific preflight block. -/
def At (i : Nat) (ps : List (Passage S)) (j n : Nat) (mem : Heap) :=
  ∃ pre p rest, ps = pre ++ p :: rest ∧ p.number = j ∧
    indexAt (countWith i) pre = n ∧ p.mem = mem

/-- The source of this transfer and its actual exit target are fixed. -/
def Transfer (i j dst : Nat) (mem after : Heap) :=
  ∃ (S : Type) (lib : Imports S) (child : Child S) (p : Passage S),
    StdLib.Realizes lib ∧ p.Valid (dispatch lib child) lib.cleanup i ∧
      p.number = j ∧ p.next = some dst ∧ p.mem = mem ∧ p.after = after

variable {back : Incoming} {fn : Nat}

theorem Trace.prior (trace : Trace i ps) (cert : uniqueFrom i back = true)
    (seen : At i ps dst n after) (site : back dst = some src)
    (zero : dst ≠ 0) (cost : paid (countWith i) ((countWith i).action src dst) = 0) :
    ∃ m, At i ps src n m ∧ Transfer i src dst m after := by
  obtain ⟨lib,fuel,depth,post,y,mem,x,std,run⟩ := trace.ran
  obtain ⟨pre,p,rest,eq,rfl,rfl,rfl⟩ := seen
  obtain ⟨init,q,rfl,ok,step,same,_⟩ := previous run eq zero
  have pos := uniqueFrom_source cert ok trace.top step site
  rw [List.append_assoc] at eq
  refine ⟨q.mem,⟨init,q,p::rest,eq,pos,?_,rfl⟩,
    S,lib,_,q,std,ok,pos,step,rfl,same⟩
  rw [next_index,command,step,pos]
  simp only [cost,Nat.add_zero]

theorem Transfer.reply (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (wired : Wired i j mem xs keep) :
    ∃ reply changed,
      StdLib.apply fn (taken i j mem) xs = some reply ∧
      effects (taken i j mem) xs reply.changes = some changed ∧
      after = replace changed (.localSlot d) reply.value := by
  obtain ⟨S,lib,child,p,std,ok,rfl,_,rfl,rfl⟩ := tr
  obtain ⟨r,event,name,result,store,_⟩ := produced pc ok rfl
  obtain ⟨values,_⟩ := wired.live ok rfl event
  have run := ok.called
  rw [event] at run
  obtain ⟨⟨_,_,kind⟩,inv⟩ := run.visible
  have arg := wired.args_eq
  simp only [front,ok.hit,Option.bind_eq_bind,Option.bind_some,kind,ok.localRun,
    inv.prepared,pure,Option.some.injEq,Prod.mk.injEq] at arg
  rw [←arg.2,←values]
  exact ⟨r.answer,r.written,std _ _ _ _ _ _ _ _ label name result,inv.changed,store⟩

theorem Transfer.put (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (wired : Wired i j mem xs keep)
    (ans : StdLib.apply fn (taken i j mem) xs = some ⟨v,[]⟩) :
    after = replace (taken i j mem) (.localSlot d) v := by
  obtain ⟨r,changed,ok,writes,eq⟩ := tr.reply pc label wired
  rw [ans] at ok
  cases ok
  have same : taken i j mem = changed := Option.some.inj writes
  rw [eq,←same]

theorem Transfer.store (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (wired : Wired i j mem xs keep)
    (ans : StdLib.apply fn (taken i j mem) xs = some ⟨v,[]⟩) (diff : d ∉ keep) :
    Kept keep mem after ∧ after (.localSlot d) = v := by
  rw [tr.put pc label wired ans]
  exact ⟨wired.saved.write _ diff,root_eq ..⟩

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
