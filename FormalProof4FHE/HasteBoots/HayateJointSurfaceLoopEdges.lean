module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopInvariant

@[expose] public section
/-! Check control-flow coverage only against possible exits of the projected Rust blocks. -/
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

def successors : Destinations → List Nat
  | .stop => []
  | .goto dest => [dest]
  | .choose arms => arms.map (·.dst)

def outgoing (m : Method) (b : Block) := successors (b.endOp.exits m.checked)

theorem Exit_out {which : Destinations}
    (path : Exit code b r which ts dst) :
    dst ∈ successors which := by
  cases path with
  | goto => exact List.mem_singleton_self _
  | branch _ seen _ => exact List.mem_map_of_mem seen

/-- Every executed transition is an edge in the release block table.
As in the MIR projection, the exceptional exit is excluded. -/
theorem outgoing_step (valid : p.Valid h cleanup i) (top : i < count)
    (ret : p.next = none → passed i p.after) :
    nextPC p.next ∈ outgoing (methods i) p.code := by
  have jump' := jump (MachineCode.start p.current) (exitOK valid.hit).1 valid.leaves ret
    () (siteHooks i p.raw.number)
  dsimp only at jump'
  rw [valid.aligned.exit,result top] at jump'
  exact Exit_out (precise jump' ())

/-- The MIR target numbering reserves zero for a return. All other
edges are checked on the underlying Rust block numbers. -/
def edgeAt (dgm : Diagram) (n : Nat) : Nat → Bool
  | 0 => true
  | dst+1 => edge dgm n dst

def legal (dgm : Diagram) (i target : Nat) : Bool :=
  decide (dgm.phase 0 = .row 0) && decide (dgm.phase target = .complete) &&
  (methods i).blocks.all fun b =>
    (outgoing (methods i) b).all (edgeAt dgm b.number)

theorem checked (cert : legal dgm i target = true) :
    dgm.phase 0 = .row 0 ∧ dgm.phase target = .complete ∧
    ∀ b ∈ (methods i).blocks, ∀ t ∈ outgoing (methods i) b,
      edgeAt dgm b.number t = true := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  exact ⟨cert.1.1,cert.1.2,cert.2⟩

theorem follows (cert : legal dgm i target = true)
    (valid : p.Valid h cleanup i) (top : i < count)
    (destination : p.next = some dst) : edge dgm p.number dst = true := by
  have moves := outgoing_step valid top (by rw [destination];simp)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [destination] at moves
  rw [num]
  exact (checked cert).2.2 _ (List.mem_of_find?_eq_some valid.project) _ moves

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
