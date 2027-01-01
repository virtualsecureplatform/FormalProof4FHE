module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopMatrix

@[expose] public section
/-! Derive successful indexing, lengths, slice views and iterators from their real arguments. -/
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

/-- Indexing can succeed only on a live row. The result borrows that
exact element of the vector passed to the import. -/
theorem Transfer.index (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (kind : StdLib.apply fn = StdLib.index)
    (wired : Wired i j mem [.pointer a₀ none,.bits n] keep)
    (mat : Matrix mem a₀ data) (diff : d ∉ keep) :
    Kept keep mem after ∧ after (.localSlot d) = .pointer (.element a₀ n) none ∧
    Row after (.element a₀ n) (data.get n).len ∧
    after = replace (taken i j mem) (.localSlot d) (.pointer (.element a₀ n) none) := by
  have now := mat.kept wired.saved
  obtain ⟨_,rows,read,widths⟩ := now
  have valid : n < data.len := by
    obtain ⟨_,_,ran,_⟩ := tr.reply pc label wired
    simp only [kind,StdLib.index,read,Option.bind_eq_bind,Option.bind_some,
      List.length_map,count_rows widths] at ran
    split at ran
    · assumption
    contradiction
  have result : StdLib.apply fn (taken i j mem) [.pointer a₀ none,.bits n] =
      some ⟨.pointer (.element a₀ n) none,[]⟩ := by
    simp only [kind,StdLib.index,read,Option.bind_eq_bind,Option.bind_some,
      List.length_map,count_rows widths,ite_eq_left valid]
  obtain ⟨keep,got⟩ := tr.store pc label wired result diff
  exact ⟨keep,got,(mat.row valid).kept keep,tr.put pc label wired result⟩

theorem Transfer.length (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (kind : StdLib.apply fn = StdLib.length)
    (wired : Wired i j mem [.pointer a₀ none] keep)
    (row : Row mem a₀ n) (diff : d ∉ keep) :
    Kept keep mem after ∧ Word after d n := by
  obtain ⟨_,xs,read,rfl⟩ := row.kept wired.saved
  have valid : xs.length < 2^64 := by
    obtain ⟨_,_,ran,_⟩ := tr.reply pc label wired
    simp only [kind,StdLib.length,HayateRustUllbcEval.vectorLen,Datum.target,
      Option.bind_eq_bind,Option.bind_some,read] at ran
    split at ran
    · assumption
    contradiction
  have result : StdLib.apply fn (taken i j mem) [.pointer a₀ none] =
      some ⟨.bits xs.length,[]⟩ := by
    simp only [kind,StdLib.length,HayateRustUllbcEval.vectorLen,Datum.target,
      Option.bind_eq_bind,Option.bind_some,read,ite_eq_left valid]
  obtain ⟨keep,got⟩ := tr.store pc label wired result diff
  exact ⟨keep,got,valid⟩

theorem Transfer.sliceView (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (kind : StdLib.apply fn = StdLib.sliceView)
    (wired : Wired i j mem [.pointer a₀ none] keep)
    (mat : Matrix mem a₀ data) (diff : d ∉ keep) :
    Kept keep mem after ∧ after (.localSlot d) = .pointer a₀ (some data.len) := by
  obtain ⟨_,rows,read,widths⟩ := mat.kept wired.saved
  refine tr.store pc label wired ?_ diff
  simp only [kind,StdLib.sliceView,read,Option.bind_eq_bind,Option.bind_some,
    List.length_map,count_rows widths]
  rfl

theorem Transfer.iterator (tr : Transfer i j dst mem after)
    (pc : producer i j = some (d,fn)) (label : StdLib.site i j = some fn)
    (kind : ∀ m xs, StdLib.apply fn m xs = StdLib.iter xs)
    (wired : Wired i j mem [.pointer a₀ (some n)] keep) (diff : d ∉ keep) :
    Kept keep mem after ∧ after (.localSlot d) = StdLib.iterator a₀ n 0 := by
  refine tr.store pc label wired ?_ diff
  rw [kind]
  rfl

theorem Row.arguments (row : Row p.mem a₀ n)
    (wired : Wired i j p.mem [.pointer a₀ none] keep) (ok : p.Valid h cleanup i)
    (loc : p.number = j) (ev : p.event = some receipt) :
    StdLib.Vector receipt.taken receipt.request.values n := by
  obtain ⟨args,kept⟩ := wired.live ok loc ev
  obtain ⟨_,xs,read,size⟩ := row.kept kept
  exact ⟨a₀,xs,args,read,size⟩

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
