module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRawPath

@[expose] public section
/-! Derive the projected register walk and tests for every finite raw Rust run with an accepted return. The observed call payloads can be fixed after execution. -/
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

theorem together {r t u : Register} {xs ys : List Instruction}
    (one : HayateRustMir.Steps xs r ts t) (two : HayateRustMir.Steps ys t us u) :
    HayateRustMir.Steps (xs ++ ys) r (ts ++ us) u := by
  induction one with
  | nil => exact two
  | cons h _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons h (ih two)

theorem instructions (b : Block) :
    b.instructions = b.statements.map Statement.interpret ++ terminal b.endOp := by
  unfold Block.instructions
  cases b.endOp with
  | ret ref => cases ref <;> rfl
  | _ => rfl

namespace Passage
variable (p : Passage S)

def assignments (i : Nat) (mark : D) :=
  localReports mark (siteHooks i p.number) p.middle p.raw.body

def operation (i : Nat) (mark : D) :=
  emitted mark i p.number p.code.endOp p.event

def controls (i : Nat) (mark : D) := leaveReports i p.code p.next p.current mark

def notes (i : Nat) (mark : D) :=
  p.assignments i mark ++ p.operation i mark ++ p.controls i mark

variable {p}

theorem Valid.projected (ok : p.Valid (dispatch lib child) lib.cleanup i)
    (top : i < count) (tr : Tracks p.mem r) (safe : safeReceipt p.event)
    (mark : D) :
    ∃ t, HayateRustMir.Steps p.code.instructions r
      (p.assignments i mark ++ p.operation i mark) t ∧ Tracks p.current t := by
  have align := ok.aligned
  have first := align.body
  rw [MachineCode.number ok.hit] at first
  obtain ⟨mid,front,seen⟩ := locals (local_targets top ok.hit) tr ok.localRun mark (siteHooks i p.number)
  obtain ⟨t,endOp,last⟩ := ok.called.steps top ok.hit seen safe mark
  rw [first] at front
  have final := align.exit
  rw [MachineCode.number ok.hit] at final
  rw [final] at endOp
  rw [instructions]
  exact ⟨t,together front endOp,last⟩

theorem Valid.next_step (ok : p.Valid (dispatch lib child) lib.cleanup i)
    (top : i < count) (tr : Tracks p.mem r) (safe : safeReceipt p.event)
    (clean : DropSafe lib.cleanup) (ret : p.next = none → passed i p.after)
    (mark : D) :
    ∃ t, Tracks p.after t ∧
      ∀ tail : List (Tick D), HayateRustMir.Walk (methods i) (nextPC p.next) t tail →
        HayateRustMir.Walk (methods i) (nextPC (some p.number)) r (p.notes i mark ++ tail) := by
  obtain ⟨t,exec,tracked⟩ := ok.projected top tr safe mark
  obtain ⟨exit,final⟩ := MachineCode.leaves clean top ok.hit ok.aligned tracked ok.leaves ret mark
  refine ⟨t,final,?_⟩
  intro tail next
  have number : p.number = p.code.number := (MachineCode.number ok.hit).symm.trans ok.aligned.number
  rw [number]
  exact .enter (List.mem_of_find?_eq_some ok.project) exec exit next

end Passage

def journal (i : Nat) (mark : Passage S → D) (ps : List (Passage S)) :=
  ps.flatMap fun p => p.notes i (mark p)

theorem Execution.walk (ok : Execution (dispatch lib child) lib.cleanup i post y pc mem x ps)
    (top : i < count) (clean : DropSafe lib.cleanup) (safe : ∀ p ∈ ps, safeReceipt p.event)
    (ret : passed i post) (mark : Passage S → D) (tr : Tracks mem r) :
    HayateRustMir.Walk (methods i) (nextPC pc) r (journal i mark ps) := by
  induction ok generalizing r with
  | done => exact .done _
  | @cons p ps valid rest ih =>
    have ends : p.next = none → passed i p.after := by
      intro eq
      rwa [←(rest.end_state eq).1]
    obtain ⟨t,tracked,step⟩ :=
      valid.next_step top tr (safe p List.mem_cons_self) clean ends (mark p)
    exact step _ (ih (fun p h => safe p (List.mem_cons_of_mem _ h)) tracked)

theorem Frame.walk (ok : Frame lib fuel depth i x mem xs post ans y)
    (clean : DropSafe lib.cleanup) (ret : passed i post)
    (trace : Execution (handler lib fuel depth) lib.cleanup i post y
        (some 0) (enter i mem xs) x ps)
    (safe : ∀ p ∈ ps, safeReceipt p.event) (mark : Passage S → D) :
    HayateRustMir.Walk (methods i) 1 (observe (enter i mem xs)) (journal i mark ps) :=
  trace.walk ok.top clean safe ret mark (start _)

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
