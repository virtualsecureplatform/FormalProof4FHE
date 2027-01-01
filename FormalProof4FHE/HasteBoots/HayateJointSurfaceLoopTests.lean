module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopData

@[expose] public section
/-! Derive every individual rotation and switch row width from the measured register operands. -/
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

theorem main_eval (a : Call α) : CorrectAt S rotation mainSlots fused.id (mainInputs a) (mainTask a) := by
  intro h cleanup p n dst valid info active zero
  obtain ⟨finish,cols,words,carry⟩ := info
  simp only [rotation] at active zero ⊢
  revert zero active
  split
  · rename_i eq
    intro _ zero
    obtain ⟨digits,x⟩ := cols eq.1
    exact same_value x.2 (by decide : 17 < 2^64)
      ((actual valid eq.1 (main_compare digits x)).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    obtain ⟨ring,x⟩ := words eq.1
    exact same_value x.2 (by decide : 2048 < 2^64)
      ((actual valid eq.1 (ring_compare ring x)).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    obtain ⟨first,x⟩ := carry eq.1
    exact same_value x.2 first.2 ((actual valid eq.1 (main_carry first x)).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    obtain ⟨_,_,tag⟩ := finish eq.1
    exact exhausted ((actual valid eq.1 (iter_main tag)).symm.trans zero)
  exact fun h _ => (h rfl).elim

theorem key_eval (a : Call α) : CorrectAt S switching sideSlots keyBatch.id (keyInputs a) (keyTask a) := by
  intro h cleanup p n dst valid info active zero
  obtain ⟨finish,cols,carry⟩ := info
  simp only [switching] at active zero ⊢
  revert zero active
  split
  · rename_i eq
    intro _ zero
    obtain ⟨digits,x⟩ := cols eq.1
    exact same_value x.2 (by decide : 14 < 2^64)
      ((actual valid eq.1 (key_compare digits x)).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    obtain ⟨first,x⟩ := carry eq.1
    exact same_value x.2 first.2 ((actual valid eq.1 (side_carry first x)).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    obtain ⟨_,_,tag⟩ := finish eq.1
    exact exhausted ((actual valid eq.1 (iter_key tag)).symm.trans zero)
  exact fun h _ => (h rfl).elim

def Inspected (lib : Imports S) (pick : Decode α S) (entry : Input α S) (i : Nat)
    (a : Call α) (x y : S) (dgm : Diagram) (facts : Readout) :=
  ∀ fuel depth mem xs post ans ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
    Reports dgm facts ps

theorem main (ord : Ordered lib pick entry fused.id a x y)
    (info : Inspected lib pick entry fused.id a x y rotation (mainInputs a)) :
    Fused (a.arg 3) false (a.arg 2).len := by
  have complete := to_end fused_goal rotation_ok (reqs := mainTask a) (by simp [rotation])
    ord (fun _ _ _ _ _ _ _ v => local_of_reports main_pins (main_eval a) v.2.2.2 v.2.1.top
      (info _ _ _ _ _ _ _ v))
  intro j hj
  exact ⟨complete j hj 0 (by decide),complete j hj 1 (by decide),complete j hj 2 (by decide)⟩

theorem key (ord : Ordered lib pick entry keyBatch.id a x y)
    (info : Inspected lib pick entry keyBatch.id a x y switching (keyInputs a)) :
    Switch (a.arg 6) (a.arg 3).len := by
  have complete := to_end switch_goal switching_ok (reqs := keyTask a) (by simp [switching])
    ord (fun _ _ _ _ _ _ _ v => local_of_reports side_pins (key_eval a) v.2.2.2 v.2.1.top
      (info _ _ _ _ _ _ _ v))
  intro j hj
  exact ⟨complete j hj 0 (by decide),complete j hj 1 (by decide)⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
