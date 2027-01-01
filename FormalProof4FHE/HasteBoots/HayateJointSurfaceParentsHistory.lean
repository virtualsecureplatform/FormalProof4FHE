module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsCoverage

@[expose] public section
/-! Recover earlier memory facts for an actual visit in the same Rust execution. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}

variable {F : Heap → Prop}

/-- A reached block together with a fact about every earlier block input,
including its own. The fact may refer to the original occupied allocations. -/
def History (lib : Imports S) (i j : Nat) (mem after : Heap) (F : Heap → Prop) :=
  ∃ fuel depth post y x ps init p tail, Execution (handler lib fuel depth) lib.cleanup i post y
    (some 0) mem x ps ∧ ps = init ++ p :: tail ∧ p.number = j ∧ p.mem = after ∧
    F after ∧ ∀ q ∈ init, F q.mem

theorem History.prior (seen : History lib i j mem after F) : Before lib i j mem after := by
  obtain ⟨_,_,_,_,_,_,init,p,tail,run,eq,loc,atp,_⟩ := seen
  exact ⟨_,_,_,_,_,_,indexAt (countWith i) init,run,init,p,tail,eq,loc,rfl,atp⟩

theorem History.segment (seen : History lib i dst mem after F)
    (cert : uniqueFrom i back = true) (top : i < count)
    (chain : Parents.segment back pcs.reverse dst srcPC = true) :
    ∃ mid, F mid ∧ Walk lib i pcs mid after := by
  obtain ⟨fuel,depth,_,_,_,_,init,p,tail,run,eq,pos,rfl,last,all⟩ := seen
  rw [←List.reverse_reverse pcs]
  generalize pcs.reverse = blocks at chain ⊢
  induction blocks generalizing dst init p tail with
  | nil => exact ⟨_,last,.nil _⟩
  | cons j earlier ih =>
    simp only [Parents.segment,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at chain
    obtain ⟨⟨nz,edge⟩,shorter⟩ := chain
    obtain ⟨front,q,rfl,ok,step,heap,_⟩ := previous run eq (by rwa [pos])
    rw [pos] at step
    have earlierPC := uniqueFrom_source cert ok top step edge
    rw [List.append_assoc] at eq
    obtain ⟨mid,prior,path⟩ := ih _ _ _ eq earlierPC (all q (by simp))
      (fun z hz => all z (List.mem_append_left _ hz)) shorter
    rw [List.reverse_cons]
    exact ⟨mid,prior,path.append (.cons ⟨q,fuel,depth,ok,earlierPC,rfl,heap⟩ (.nil _))⟩

theorem Before.induct (seen : Before lib i dst mem after)
    (closed : backwards i zone = true) (top : i < count) (stop : zone dst = true)
    (start : F mem) (step : ∀ j m₀ m₁, zone j = true → History lib i j mem m₀ F →
      F m₀ → Transition lib i j m₀ m₁ → F m₁) : F after := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,rfl,idx,rfl⟩ := seen
  clear idx
  suffices F p.mem ∧ ∀ q ∈ init, F q.mem from this.1
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    rw [←(Loop.begins run).2.1]
    exact ⟨start,by simp⟩
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have prior := prior_member closed valid top next stop
    obtain ⟨last,all⟩ := ih q (p::tail) eq prior
    refine ⟨step q.number q.mem p.mem prior
      ⟨_,_,_,_,_,_,pre,q,p::tail,run,eq,rfl,rfl,last,all⟩ last
      ⟨q,fuel,depth,valid,rfl,rfl,heap⟩,?_⟩
    intro z h
    rcases List.mem_append.mp h with prev | same
    · exact all z prev
    cases List.mem_singleton.mp same
    exact last

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
