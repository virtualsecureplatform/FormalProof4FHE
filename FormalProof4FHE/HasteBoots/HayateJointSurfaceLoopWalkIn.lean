module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopCells

@[expose] public section
/-! Recover the finite entry path by checking its incoming edges. -/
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

namespace Prelude
variable {Q : Cell} {left : Bool} {root cfg : Addr}
open HayateRustVerifiers (role gates packet)
open Scratch (RotationData SwitchData Protected)
open HayateRustCalls (Value)

open Scratch (unchanged)
variable {back : Incoming} {pcs rest pre : List Nat} {origin : Heap}

/-- A single instruction block with its actual before and after
heaps. The host never changes between blocks. -/
def Transition (lib : Imports S) (i j : Nat) (mem after : Heap) :=
  ∃ (p : Passage S), ∃ fuel depth, p.Valid (handler lib fuel depth) lib.cleanup i ∧
    p.number = j ∧ p.mem = mem ∧ p.after = after

inductive Walk (lib : Imports S) (i : Nat) : List Nat → Heap → Heap → Prop
  | nil (mem : Heap) : Walk lib i [] mem mem
  | cons {j : Nat} {pcs : List Nat} {mem next post : Heap}
      (step : Transition lib i j mem next) (tail : Walk lib i pcs next post) :
      Walk lib i (j :: pcs) mem post

theorem Walk.append (left : Walk lib i pre mem after) (right : Walk lib i rest after post) :
    Walk lib i (pre ++ rest) mem post := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first (ih right)

theorem Walk.split (path : Walk lib i (pre ++ rest) mem post) :
    ∃ mid, Walk lib i pre mem mid ∧ Walk lib i rest mid post := by
  induction pre generalizing mem with
  | nil => exact ⟨mem,.nil mem,path⟩
  | cons j pre ih =>
    cases path with
    | cons first tail =>
      obtain ⟨mid,x,y⟩ := ih tail
      exact ⟨mid,.cons first x,y⟩

theorem Walk.uncons (path : Walk lib i (j :: pcs) mem post) :
    ∃ mid, Transition lib i j mem mid ∧ Walk lib i pcs mid post := by
  cases path with
  | cons first tail => exact ⟨_,first,tail⟩

theorem Walk.finish (path : Walk lib i [] mem after) : after = mem := by
  cases path
  rfl

theorem Walk.single (path : Walk lib i [j] mem after) : Transition lib i j mem after := by
  obtain ⟨mid,one,tail⟩ := path.uncons
  rwa [tail.finish]

/-- Verify uniqueness of the incoming edges used by the segment,
including the absence of back edges into the entry block. -/
def certified (i : Nat) (back : Incoming) :=
  uniqueFrom i back && (methods i).blocks.all fun b =>
    !((outgoing (methods i) b).contains 1)

def links (back : Incoming) : List Nat → Nat → Bool
  | [],dst => dst == 0
  | j :: earlier,dst => dst != 0 && back dst == some j && links back earlier j

theorem first_visit (cert : certified i back = true) (top : i < count)
    (run : Execution h cleanup i post y (some 0) mem x ps)
    {init tail : List (Passage S)}
    (eq : ps = init ++ p :: tail) (zero : p.number = 0) : p.mem = mem := by
  rcases List.eq_nil_or_concat' init with rfl | ⟨front,q,rfl⟩
  · rw [eq] at run
    exact (begins run).2.1.symm
  rw [List.append_assoc] at eq
  obtain ⟨valid,more⟩ := at_tail (pre := front) run eq
  have loc := (begins more).1
  rw [zero] at loc
  have move := outgoing_step valid top (by rw [loc];simp)
  rw [loc] at move
  have no := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 q.code
    (List.mem_of_find?_eq_some valid.project)
  have bad : 1 ∈ outgoing (methods i) q.code := move
  simp [bad] at no

theorem backward (cert : certified i back = true) (top : i < count)
    (route : links back pcs dst = true)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps)
    (seen : At i ps dst n after) : Walk lib i pcs.reverse mem after := by
  obtain ⟨init,p,tail,eq,pos,idx,rfl⟩ := seen
  clear idx
  induction pcs generalizing dst init p tail with
  | nil =>
    have z := first_visit cert top run eq (pos.trans (beq_iff_eq.mp route))
    rw [z,List.reverse_nil]
    exact .nil _
  | cons j pcs ih =>
    simp only [links,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at route
    obtain ⟨⟨nz,edge⟩,chain⟩ := route
    obtain ⟨front,q,rfl,ok,step,heap,_⟩ := previous run eq (by rwa [pos])
    rw [pos] at step
    have numberAt := uniqueFrom_source (Bool.and_eq_true_iff.mp cert).1 ok top step edge
    rw [List.append_assoc] at eq
    have before := ih chain front q (p::tail) eq numberAt
    rw [List.reverse_cons]
    exact before.append (.cons ⟨q,fuel,depth,ok,numberAt,rfl,heap⟩ (.nil _))

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
