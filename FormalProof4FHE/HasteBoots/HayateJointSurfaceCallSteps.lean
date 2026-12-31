module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePoll

@[expose] public section
/-! Recover the instruction events of calls from their actual return values. The monitor never controls the underlying evaluator. -/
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

def simple : Callee → Bool
  | .other | .visit _ | .result _ | .expectTrue _ | .expectFalse _ => true
  | _ => false

theorem simple_mode (ok : coding i j inv = true)
    (link : Results.linkedCall i j inv = true) (other : Results.lookup inv.func = none) :
    simple (mode i j inv) = true := by
  obtain ⟨d,dst⟩ := addressable ok
  have regular := Results.unhandled link other
  have rule := (Bool.and_eq_true_iff.mp ok).2
  unfold mode callee
  rw [dst]
  cases e : siteHooks i j <;> rw [e] at rule <;> try contradiction
  · exact congrArg simple regular
  · rfl
  · cases releaseLayout.resultType inv.dest.ty <;> simp [simple]
  · rfl

theorem no_report (v : Datum) (inv : Invocation) : record v (regular inv) = none := by
  simp only [regular]
  repeat' first | rfl | split

theorem report_reference (ok : coding i j inv = true) (v : Datum) :
    (record v (mode i j inv)).map Prod.fst = reference (siteHooks i j) := by
  obtain ⟨d,dst⟩ := addressable ok
  have rule := (Bool.and_eq_true_iff.mp ok).2
  unfold mode callee
  rw [dst]
  cases e : siteHooks i j <;> rw [e] at rule <;> try contradiction
  · simp [no_report,reference]
  · rfl
  · cases releaseLayout.resultType inv.dest.ty <;> simp [record,reference]
  · rfl

theorem reports {flag : Bool} (ok : coding i j inv = true)
    (marked : record v (mode i j inv) = some (ref,flag)) :
    reference (siteHooks i j) = some ref := by
  rw [←report_reference ok v,marked]
  rfl

theorem Tracks.poll (tr : Tracks mem r) (v : Datum) (d : Nat) (how : Poll) :
    Tracks (replace mem (.localSlot d) v) (HayateRustMir.set r d (tagFor how v)) := by
  apply tr.stored
  intro k h
  unfold tagFor
  rw [h]
  rfl

theorem simple_steps (tr : Tracks mem r) (basic : simple meth = true)
    (v : Datum) (d : Nat) (mark : D) :
    ∃ t, HayateRustMir.Steps (meth.interpret d) r (callReports mark v meth) t ∧
      Tracks (replace mem (.localSlot d) v) t := by
  cases meth <;> try contradiction
  · exact ⟨_,.cons (.put _ _ _ .any trivial) (.nil _),tr.poll v d .result⟩
  · exact ⟨_,.cons (.visit _ _ _) (.cons (.put _ _ _ .any trivial) (.nil _)),tr.poll v d .result⟩
  all_goals
    first
    | exact ⟨_,.cons (.invoke _ _ _ _ .result mark .none) (.nil _),tr.poll v d .result⟩
    | exact ⟨_,.cons (.invoke _ _ _ _ .expectFalse mark .none) (.nil _),tr.poll v d .expectFalse⟩
    | exact ⟨_,.cons (.invoke _ _ _ _ .expectTrue mark .none) (.nil _),tr.poll v d .expectTrue⟩

theorem InvocationAt.plumbing
    (ok : InvocationAt (dispatch lib child) i j x mem inv req current ans updated after y)
    (link : Results.linkedCall i j inv = true)
    (atOp : Results.lookup inv.func = some (id,op)) :
    y = x ∧ ans.changes = [] ∧ updated = current ∧
      Results.evaluate lib.payload id op current req.values = some ans.value := by
  have prep := ok.prepared
  have same := (HayateRustUllbcCall.prepared prep).1
  have decl := Results.recognized link atOp
  have dest : implementation i j req.func = none := by
    rw [resolved i j prep,decl.1,route,declaration,Option.bind_some,decl.2.1]
  have run := ok.called
  rw [dispatch,dest,same,atOp] at run
  obtain ⟨v,eval,eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  have changed := ok.changed
  cases changed
  exact ⟨rfl,rfl,rfl,eval⟩

theorem InvocationAt.steps
    (exec : InvocationAt (dispatch lib child) i j x mem inv req current ans updated after y)
    (ok : coding i j inv = true) (link : Results.linkedCall i j inv = true)
    (safe : Plain current req.values ans.changes)
    (tr : Tracks mem r) (mark : D) :
    let meth := mode i j inv
    ∃ t, HayateRustMir.Steps (meth.interpret (inv.dest.base.getD 0)) r
      (callReports mark ans.value meth) t ∧ Tracks after t := by
  obtain ⟨d,dst⟩ := addressable ok
  have base : inv.dest.base.getD 0 = d := by
    cases e : inv.dest <;> rw [e] at dst <;> cases dst
    rfl
  dsimp only
  rw [base]
  cases atOp : Results.lookup inv.func with
  | none =>
    have tr' := (tr.keep (MachineCode.prepared exec.prepared)).keep (changes safe exec.changed)
    rw [direct_write dst exec.placed]
    exact simple_steps tr' (simple_mode ok link atOp) _ _ _
  | some pair =>
    rcases pair with ⟨id,op⟩
    obtain ⟨_,_,rfl,eval⟩ := exec.plumbing link atOp
    have silent := (Results.recognized link atOp).2.2.1
    have quiet := Option.map_eq_none_iff.mp ((report_reference ok ans.value).trans silent)
    rw [callReports,quiet]
    exact Results.steps link atOp ok dst tr exec.prepared eval exec.placed

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
