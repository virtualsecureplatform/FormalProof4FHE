module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshMarkers
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRanks

@[expose] public section
/-! Check the result-site ranks, operand indices and every release edge in the Lean kernel. -/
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
namespace Fresh
variable {dst idx : Nat} {span : HayateRustRun.Span α S}
    {pre restSteps : List (Passage S)}

/-- Number of one-time results allowed before a given block and
before invocation of a given result site. The packed bytes are
untrusted until checked against every edge. -/
def rank (i j : Nat) := (blockRanks i >>> (8*j)) % 256
def prior (i idx : Nat) := (siteRanks i >>> (8*idx)) % 256

def label (i j : Nat) := marker (siteHooks i j)

def records (i j : Nat) : Bool :=
  match label i j with
  | some ref => (site i ref).once
  | none => false

def fits (i j : Nat) : Bool :=
  match label i j with
  | some ref =>
    (site i ref).operands[ref.form]?.isSome &&
      (!(site i ref).once || prior i ref.letter == rank i j)
  | none => true

def forward (i j : Nat) : Nat → Bool
  | 0 => true
  | next+1 => decide (rank i j + (records i j).toNat ≤ rank i next)

def verified (i : Nat) (b : Block) :=
  fits i b.number && (Loop.outgoing (methods i) b).all (forward i b.number)

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 120000 in
theorem certificate :
    (List.range count).all (fun i => (methods i).blocks.all (verified i)) = true := by
  decide +kernel

theorem certified (top : i < count) (valid : p.Valid h cleanup i) :
    fits i p.number = true ∧
      ∀ t ∈ Loop.outgoing (methods i) p.code, forward i p.number t = true := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp certificate i (List.mem_range.mpr top))
    p.code (List.mem_of_find?_eq_some valid.project)
  have eq := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [eq]
  simpa only [verified,Bool.and_eq_true,List.all_eq_true] using cert

theorem progress (top : i < count) (valid : p.Valid h cleanup i)
    (next : p.next = some dst) :
    rank i p.number + (records i p.number).toNat ≤ rank i dst := by
  have edge := Loop.outgoing_step valid top (by rw [next];simp)
  rw [next] at edge
  exact of_decide_eq_true ((certified top valid).2 _ edge)

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
