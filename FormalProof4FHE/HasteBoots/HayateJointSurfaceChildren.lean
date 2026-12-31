module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMarkerRoles

@[expose] public section
/-! An accepted private call has a real nested frame with the same moved operands, library states and exported answer. The parent did not manufacture a success event. -/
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

theorem Passage.Valid.nested (ok : p.Valid (handler lib fuel depth) lib.cleanup i)
    (top : i < count) (privateSite : (site i ref).target = .body k)
    (visit : Tick.call ref true data ∈ p.notes i mark) :
    ∃ ev d post, p.event = some ev ∧ data = mark ∧ depth = d+1 ∧
      Frame lib fuel d k p.start ev.taken ev.request.values post ev.answer p.stop ∧
      passed k post := by
  obtain ⟨ev,event,seen,same⟩ := ok.real top privateSite visit
  have obs := ok.called
  rw [event] at obs
  obtain ⟨⟨dest,unwind,term⟩,called⟩ := obs.visible
  have coded := coherent top ok.hit term
  have named := reports coded seen
  have routeTo := (private_call coded called.prepared named privateSite).1
  have returnedValue := called.called
  rw [handler,dispatch,routeTo] at returnedValue
  cases depth with
  | zero => contradiction
  | succ d =>
    obtain ⟨post,frame⟩ := child_iff.mp returnedValue
    exact ⟨ev,d,post,event,same,rfl,frame,
      returned top ok.hit term called.prepared routeTo seen frame.returned⟩

theorem Passage.Valid.entered (ok : p.Valid (handler lib fuel depth) lib.cleanup i)
    (top : i < count) (privateSite : (site i ref).target = .body k)
    (visit : Tick.call ref true data ∈ p.notes i mark) :
    ∃ ev d post, p.event = some ev ∧ depth = d+1 ∧
      Frame lib fuel d k p.start ev.taken ev.request.values post ev.answer p.stop ∧
      (post (.localSlot 0)).present = some
        (HayateRustUllbcRelocate.value HayateRustUllbcRelocate.push ev.answer.value) ∧
      (checked k = true → tagOrBits ev.answer.value = some 0) := by
  obtain ⟨ev,d,post,event,_,size,frame,ret⟩ := ok.nested top privateSite visit
  refine ⟨ev,d,post,event,size,frame,(reply_iff.mp frame.returned).1,?_⟩
  intro ck
  rw [preserved_tag frame.returned]
  exact ret ck

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
