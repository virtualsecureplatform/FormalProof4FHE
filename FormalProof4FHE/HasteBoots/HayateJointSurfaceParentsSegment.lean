module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsFront

@[expose] public section
/-! Track the original roots through arbitrary returns to loop headers. -/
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

/-- Peel any fixed sequence of mandatory immediate predecessors, leaving
the earlier run unconstrained. -/
def segment (back : Incoming) : List Nat → Nat → Nat → Bool
  | [],dst,start => dst == start
  | j :: earlier,dst,start => dst != 0 && back dst == some j && segment back earlier j start

theorem Before.segment (seen : Before lib i dst mem after)
    (cert : uniqueFrom i back = true) (top : i < count)
    (chain : Parents.segment back pcs.reverse dst srcPC = true) :
    ∃ mid, Before lib i srcPC mem mid ∧ Walk lib i pcs mid after := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,pos,idx,rfl⟩ := seen
  clear idx
  rw [←List.reverse_reverse pcs]
  generalize pcs.reverse = blocks at chain ⊢
  induction blocks generalizing dst init p tail with
  | nil =>
    obtain rfl := beq_iff_eq.mp chain
    exact ⟨p.mem,⟨_,_,_,_,_,_,indexAt (countWith i) init,run,
      init,p,tail,eq,pos,rfl,rfl⟩,.nil _⟩
  | cons j earlier ih =>
    simp only [Parents.segment,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at chain
    obtain ⟨⟨nz,edge⟩,shorter⟩ := chain
    obtain ⟨front,q,rfl,ok,step,heap,_⟩ := previous run eq (by rwa [pos])
    rw [pos] at step
    have earlierPC := uniqueFrom_source cert ok top step edge
    rw [List.append_assoc] at eq
    obtain ⟨mid,prior,path⟩ := ih _ _ _ eq earlierPC shorter
    rw [List.reverse_cons]
    exact ⟨mid,prior,path.append (.cons ⟨q,fuel,depth,ok,earlierPC,rfl,heap⟩ (.nil _))⟩

def closedEdge (zone : Nat → Bool) (src : Nat) : Nat → Bool
  | 0 => true
  | dst+1 => !zone dst || zone src

def backwards (i : Nat) (zone : Nat → Bool) :=
  (methods i).blocks.all fun b => (outgoing (methods i) b).all (closedEdge zone b.number)

theorem prior_member (cert : backwards i zone = true)
    (valid : p.Valid h cleanup i) (top : i < count) (step : p.next = some dst)
    (member : zone dst = true) : zone p.number = true := by
  have moves := outgoing_step valid top (by rw [step];simp)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [step] at moves
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp cert p.code (List.mem_of_find?_eq_some valid.project)) _ moves
  simpa only [nextPC,closedEdge,member,Bool.not_true,Bool.false_or,←num] using checked

/-- Induction on the actual prefix, independent of the number of loop
iterations. The step receives the path to its own block for resolving
loans prepared by earlier blocks. -/
theorem Before.kept (seen : Before lib i dst mem after)
    (closed : backwards i zone = true) (top : i < count) (stop : zone dst = true)
    (step : ∀ j m₀ m₁, zone j = true → Before lib i j mem m₀ →
      Transition lib i j m₀ m₁ → Wiring.Kept keep m₀ m₁) :
    Wiring.Kept keep mem after := by
  obtain ⟨fuel,depth,post,y,x,ps,_,run,init,p,tail,eq,rfl,idx,rfl⟩ := seen
  clear idx
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    rw [←(Loop.begins run).2.1]
    exact unchanged ..
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have prior := prior_member closed valid top next stop
    have earlier := ih q (p::tail) eq prior
    exact earlier.trans (step _ _ _ prior
      ⟨_,_,_,_,_,_,indexAt (countWith i) pre,run,pre,q,_,eq,rfl,rfl,rfl⟩
      ⟨q,fuel,depth,valid,rfl,rfl,heap⟩)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
