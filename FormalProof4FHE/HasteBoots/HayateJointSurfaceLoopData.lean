module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSlots

@[expose] public section
/-! Separate indices, operand storage and iterator results from the conclusions of the two gate loops. -/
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

abbrev Readout := Nat → Nat → Heap → Prop

/-- The only row-specific evidence used here is the value of the live
operands on entry to one block. The index counts the completed traversals
of the corresponding gate loop in the preceding execution prefix. -/
def Reports (dgm : Diagram) (facts : Readout) (ps : List (Passage S)) :=
  ∀ pre p rest, ps = pre ++ p :: rest → facts (indexAt dgm pre) p.number p.mem

def CorrectAt (S : Type) (dgm : Diagram) (pins : Pins) (i : Nat) (facts : Readout)
    (reqs : Demand) :=
  ∀ {h : Handler S} {cleanup : Dispose} {p : Passage S} {n dst : Nat},
    p.Valid h cleanup i → facts n p.number p.mem →
    dgm.action p.number dst ≠ .keep →
    observe p.current (pins (dgm.action p.number dst)) = 0 →
    covers reqs n (dgm.action p.number dst)

variable {pins : Pins} {facts : Readout}

theorem local_of_reports (pinsOk : pinned dgm pins i = true)
    (decideMove : CorrectAt S dgm pins i facts reqs)
    (run : Execution h cleanup i post y pc mem x ps)
    (top : i < count) (obs : Reports dgm facts ps) : Local dgm reqs ps := by
  intro pre p rest eq
  have live : p ∈ ps := by rw [eq];exact List.mem_append_right _ List.mem_cons_self
  have valid := block_at run live
  cases next : p.next with
  | none => simp [command,next,covers]
  | some dst =>
    simp only [command,next]
    by_cases silent : dgm.action p.number dst = .keep
    · rw [silent];exact True.intro
    exact decideMove valid (obs pre p rest eq) silent (reads pinsOk valid top next silent)

def Iteration (mem : Heap) (slot j count : Nat) :=
  ∃ decl fields, mem (.localSlot slot) = .data decl (some (decide (j < count)).toNat) fields

theorem exhausted {j count : Nat} (empty : (decide (j < count)).toNat = 0) :
    count ≤ j := by simpa using empty

def mainInputs (a : Call α) : Readout := fun j pc mem =>
  let data := a.arg 3
  let br := (data.get 5).get 0
  (pc = 86 → Iteration mem 95 j (a.arg 2).len) ∧
  (pc = 93 → Word mem 68 8 ∧ Word mem 101 ((data.get 1).get j).len) ∧
  (pc = 107 → HayateRustUllbcHeap.read (ringMemory mem) ringField = some (.bits 1024) ∧
    Word mem 110 ((data.get 3).get j).len) ∧
  (pc = 122 → Word mem 87 (br.get 0).len ∧ Word mem 118 (br.get j).len)

def keyInputs (a : Call α) : Readout := fun j pc mem =>
  let data := a.arg 6
  let br := (data.get 3).get 0
  (pc = 95 → Iteration mem 101 j (a.arg 3).len) ∧
  (pc = 133 → Word mem 47 13 ∧ Word mem 129 ((data.get 0).get j).len) ∧
  (pc = 149 → Word mem 93 (br.get 0).len ∧ Word mem 137 (br.get j).len)

def mainTask (a : Call α) : Demand where
  total := (a.arg 2).len
  holds t j :=
    let data := a.arg 3
    let br := (data.get 5).get 0
    match t with
    | 0 => ((data.get 1).get j).len = 17
    | 1 => ((data.get 3).get j).len = 2048
    | 2 => (br.get j).len = (br.get 0).len
    | _ => False

def keyTask (a : Call α) : Demand where
  total := (a.arg 3).len
  holds t j :=
    let data := a.arg 6
    let br := (data.get 3).get 0
    match t with
    | 0 => ((data.get 0).get j).len = 14
    | 1 => (br.get j).len = (br.get 0).len
    | _ => False

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
