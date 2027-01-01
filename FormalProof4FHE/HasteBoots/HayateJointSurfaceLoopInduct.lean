module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopHop

@[expose] public section
/-! Induct on the position of a visited block in the actual execution of one Rust frame. -/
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

def cost (i src dst : Nat) := paid (countWith i) ((countWith i).action src dst)

abbrev Fact := Nat → Heap → Prop

/-- The induction step follows a real successful transfer. The row
number is the prefix sum from the previously checked loop diagram. -/
def Along (i : Nat) (ps : List (Passage S)) (P : Nat → Fact) (src dst : Nat) :=
  ∀ n mem after, At i ps src n mem → Hop i src dst mem after →
    P src n mem → P dst (n + cost i src dst) after

variable {P : Nat → Fact}

theorem Path.induct_at (path : Path i ps) (top : i < count)
    (entry : ∀ m, P 0 0 m)
    (step : ∀ src dst, ∀ b ∈ (methods i).blocks, b.number = src →
      dst+1 ∈ outgoing (methods i) b → Along i ps P src dst)
    (seen : At i ps j n mem) : P j n mem := by
  obtain ⟨lib,fuel,depth,post,y,base,x,std,safe,run⟩ := path
  obtain ⟨pre,p,rest,eq,rfl,rfl,rfl⟩ := seen
  suffices all : ∀ len, ∀ (a : List (Passage S)) (p : Passage S) rest, a.length = len → ps = a ++ p :: rest →
      P p.number (indexAt (countWith i) a) p.mem from all _ _ _ _ rfl eq
  intro len
  induction len with
  | zero =>
    intro a p rest len eq
    have zero := List.length_eq_zero_iff.mp len
    subst a
    rw [eq] at run
    have loc := Option.some.inj (begins run).1.symm
    rw [loc]
    exact entry _
  | succ len ih =>
    intro a p rest length eq
    rcases List.eq_nil_or_concat' a with rfl | ⟨init,q,rfl⟩
    · contradiction
    simp only [List.length_append,List.length_singleton,Nat.succ.injEq] at length
    rw [List.append_assoc] at eq
    obtain ⟨ok,tail⟩ := at_tail (pre := init) run eq
    obtain ⟨next,heap,_⟩ := begins tail
    have edges := outgoing_step ok top (by rw [next];simp)
    rw [next] at edges
    have num := (MachineCode.number ok.hit).symm.trans ok.aligned.number
    have here : At i ps q.number (indexAt (countWith i) init) q.mem :=
      ⟨init,q,p::rest,eq,rfl,rfl,rfl⟩
    have hop : Hop i q.number p.number q.mem p.mem :=
      ⟨S,lib,q,fuel,depth,std,safe,ok,rfl,next,rfl,heap⟩
    rw [next_index,command,next]
    exact step _ _ q.code (List.mem_of_find?_eq_some ok.project) num.symm edges
      _ _ _ here hop (ih init q (p::rest) length eq)

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
