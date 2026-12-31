module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMachine

@[expose] public section
/-! Relate actual private returns to the passing call events in the control program. An absent tag cannot stand in for Ok. -/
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

/-- Use a rejecting default for an uninterpretable scalar destination.
A well-typed reply has a discriminant or a Boolean at every poll. -/
def tagFor (how : Poll) (v : Datum) :=
  (tagOrBits v).getD (match how with | .expectTrue => 0 | _ => 1)

def label (how : Poll) (v : Datum) := how.accept (tagFor how v)

def record (v : Datum) : Callee → Option (SiteRef × Bool)
  | .visit ref => some (ref,true)
  | .result ref => some (ref,label .result v)
  | .expectFalse ref => some (ref,label .expectFalse v)
  | .expectTrue ref => some (ref,label .expectTrue v)
  | _ => none

def callReports (mark : D) (v : Datum) (meth : Callee) :=
  match record v meth with
  | some (ref,pass) => [Tick.call ref pass mark]
  | none => []

theorem poll_bit (h : label .result v = true) : tagOrBits v = some 0 := by
  cases e : tagOrBits v with
  | none => simp [label,Poll.accept,tagFor,e] at h
  | some n =>
    simp only [label,Poll.accept,tagFor,e,Option.getD_some,beq_iff_eq] at h
    rw [h]

def mode (i j : Nat) (inv : Invocation) :=
  callee releaseLayout (siteHooks i j) inv

def returnsResult : Callee → Bool
  | .result _ => true
  | _ => false

def privateMode (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. =>
    match route i raw.number inv.func with
    | none => true
    | some k => !checked k || returnsResult (mode i raw.number inv)
  | _ => true

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 82000 in
theorem private_modes :
    (List.range count).all (fun i => (sourceBody i).blocks.all (privateMode i)) = true := by
  decide +kernel

theorem result_call (top : i < count) (hit : source i j = some raw)
    (term : raw.exit = .call inv d u) (got : prepare mem inv = some (req,after))
    (routeTo : implementation i j req.func = some k)
    (seen : record v (mode i j inv) = some (ref,true)) :
    checked k = true → tagOrBits v = some 0 := by
  intro returns
  have h := List.all_eq_true.mp (List.all_eq_true.mp private_modes i (List.mem_range.mpr top))
    raw (List.mem_of_find?_eq_some hit)
  rw [resolved i j got] at routeTo
  simp only [privateMode,term,number hit,routeTo,returns,Bool.not_true,Bool.false_or] at h
  cases e : mode i j inv <;> rw [e] at h seen <;> try contradiction
  exact poll_bit (Prod.mk.inj (Option.some.inj seen)).2

theorem returned (top : i < count) (hit : source i j = some raw)
    (term : raw.exit = .call inv d u) (got : prepare mem inv = some (req,after))
    (routeTo : implementation i j req.func = some k)
    (seen : record ans.value (mode i j inv) = some (ref,true))
    (ret : reply k after req.values post = some ans) : passed k post := by
  intro check
  rw [←preserved_tag ret]
  exact result_call top hit term got routeTo seen check

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
