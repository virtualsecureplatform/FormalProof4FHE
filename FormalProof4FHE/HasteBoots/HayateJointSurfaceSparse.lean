module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOneMark

@[expose] public section
/-! Prove uniqueness of a block's call record from the extracted Rust hook and actual exit. -/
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

/-- Even with the final comparison, the exit checks and a short-circuit
marker, a single basic block can record at most one invocation. -/
def Sparse (mark : D) (ts : List (Tick D)) : Prop :=
  ∃ pre post : List Guard, ∃ mid, One mark mid ∧
    ts = pre.map Tick.test ++ mid ++ post.map Tick.test

theorem local_site (seen : Tick.call ref flag data ∈ p.assignments i mark) :
    siteHooks i p.number = .comparison ref := local_hook seen

theorem last_site (ok : p.Valid h cleanup i)
    (seen : Tick.call ref flag data ∈ closing mark p.current p.code.endOp) :
    siteHooks i p.number = .trailer ref := by
  have termEq := ok.aligned.exit
  rw [MachineCode.number ok.hit] at termEq
  rw [←termEq] at seen
  exact last_hook seen

theorem op_site (ok : p.Valid h cleanup i) (top : i < count)
    (seen : Tick.call ref flag data ∈ p.operation i mark) :
    reference (siteHooks i p.number) = some ref ∨ siteHooks i p.number = .result ref := by
  unfold Passage.operation at seen
  cases e : p.event with
  | none =>
    have termEq := ok.aligned.exit
    rw [MachineCode.number ok.hit] at termEq
    rw [e,←termEq] at seen
    exact .inr (ret_hook seen)
  | some ev =>
    have observed := ok.called
    rw [e] at observed
    obtain ⟨⟨_,_,invoked⟩,_⟩ := observed.visible
    rw [e,emitted,callReports] at seen
    split at seen
    · rename_i idx pass eq
      rw [List.mem_singleton] at seen
      cases seen
      exact .inl (reports (coherent top ok.hit invoked) eq)
    contradiction

theorem inline_only (ok : p.Valid h cleanup i) (top : i < count)
    (rule : (∃ ref, siteHooks i p.number = .comparison ref) ∨
      (∃ ref, siteHooks i p.number = .trailer ref)) :
    p.operation i mark = [] := by
  rcases (show One mark (p.operation i mark) from oneOp) with done|⟨ref,flag,eq⟩
  · exact done
  have siteRule := op_site ok top (show Tick.call ref flag mark ∈ p.operation i mark from
    eq.symm ▸ List.mem_singleton_self _)
  rcases rule with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] at siteRule <;>
    rcases siteRule with impossible|impossible <;> contradiction

end Blocks

theorem Passage.Valid.sparse (ok : p.Valid h cleanup i) (top : i < count) (mark : D) :
    Blocks.Sparse mark (p.notes i mark) := by
  let guards := probes (methods i) p.code (nextPC p.next)
  have start : Blocks.One mark (p.assignments i mark) := Blocks.oneLocal
  have last : Blocks.One mark (closing mark p.current p.code.endOp) := Blocks.oneLast
  rcases last with no|⟨ref,flag,last⟩
  · have one : Blocks.One mark (p.assignments i mark ++ p.operation i mark) := by
      rcases start with empty|⟨ref,flag,step⟩
      · rw [empty,List.nil_append]; exact Blocks.oneOp
      have first : siteHooks i p.number = .comparison ref := Blocks.local_site
        (show Tick.call ref flag mark ∈ p.assignments i mark by rw [step];exact List.mem_cons_self)
      rw [Blocks.inline_only ok top (.inl ⟨_,first⟩),List.append_nil]
      exact Blocks.oneLocal
    refine ⟨[],guards,_,one,?_⟩
    simp only [notes,controls,leaveReports,no,List.append_nil,List.map_nil,List.nil_append,guards]
  have trailer : siteHooks i p.number = .trailer ref := Blocks.last_site ok
    (show Tick.call ref flag mark ∈ closing mark p.current p.code.endOp by
      rw [last];exact List.mem_cons_self)
  have silent : p.assignments i mark = [] := by
    rcases start with empty|⟨r,b,step⟩
    · exact empty
    have first := Blocks.local_site
      (show Tick.call r b mark ∈ p.assignments i mark by rw [step];exact List.mem_cons_self)
    rw [trailer] at first
    contradiction
  refine ⟨guards,[],[.call ref flag mark],.inr ⟨_,_,rfl⟩,?_⟩
  simp only [notes,controls,leaveReports,last,silent,Blocks.inline_only ok top (.inr ⟨_,trailer⟩),
    List.append_nil,List.map_nil,List.nil_append,guards]

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
