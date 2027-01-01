module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsWriteback

@[expose] public section
/-! Induction on the actual Rust evaluator discharges mutable-loan checks at every stack depth. -/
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
namespace Cells
open HayateRustUllbcRelocate (value push)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {decl : Nat} {ev : Receipt}

def Safe (h : Handler S) :=
  ∀ i j x mem req ans y, h i j x mem req = some (ans,y) → Admissible mem req.values ans.changes

def SafeChild (child : Child S) :=
  ∀ i x mem xs ans y, child i x mem xs = some (ans,y) → Admissible mem xs ans.changes

theorem dispatched (foreign : Foreign lib) (nested : SafeChild child) :
    Safe (dispatch lib child) := by
  intro i j x mem req ans y run
  unfold dispatch at run
  split at run
  · exact nested _ _ _ _ _ _ run
  split at run
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    exact empty
  exact (foreign _ _ _ _ _ _ _ run).1

theorem call_safe (safe : Safe h) (top : i < count) (hit : source i j = some raw)
    (run : call h i j x mem raw.exit = some (after,y)) : Preserves mem after := by
  cases last : raw.exit <;> rw [last] at run
  case call inv k u =>
    obtain ⟨req,current,ans,updated,exec⟩ :=
      invoked (inv := inv) (i := i) (j := j) (h := h) (x := x) (mem := mem) run
    exact observed_call exec (coherent top hit last) (safe _ _ _ _ _ _ _ exec.called)
  all_goals cases run;exact .refl _

theorem body (safe : Safe h) (clean : Cleanup cleanup) (top : i < count)
    (hit : source i j = some raw) (run : block h cleanup i raw mem x = some (pc,after,y)) :
    Preserves mem after := by
  obtain ⟨mid,cur,steps,called,exited⟩ := block_parts run
  rw [number hit] at called
  exact ((local_body top hit steps).trans (call_safe safe top hit called)).trans
    (left_stable clean exited)

theorem loop (safe : Safe h) (clean : Cleanup cleanup) (top : i < count)
    (ok : run h cleanup i gas pc mem x = some (post,y)) : Preserves mem post := by
  obtain ⟨_,trace,bound⟩ := recorded ok
  clear ok bound
  induction trace with
  | done => exact .refl _
  | cons valid rest ih => exact (body safe clean top valid.hit valid.executed).trans ih

theorem Boundary.children (ok : Boundary lib) (fuel depth : Nat) :
    SafeChild (MachineCode.children lib fuel depth) := by
  induction depth with
  | zero => intro i x mem xs ans y ret;contradiction
  | succ depth ih =>
    intro i x mem xs ans y run
    obtain ⟨post,frame⟩ := child_iff.mp run
    have kept := loop (dispatched ok.foreign ih) ok.cleanup frame.top frame.ran
    exact kept.reply frame.returned

theorem Boundary.frame (ok : Boundary lib) (exec : Frame lib fuel depth i x mem xs post ans y) :
    Preserves (enter i mem xs) post :=
  loop (dispatched ok.foreign (ok.children fuel depth)) ok.cleanup exec.top exec.ran

/-- The two writeback and hidden-call clauses now hold on every block,
without a reachability or success assumption on the enclosing frame. -/
theorem Boundary.changes (ok : Boundary lib) : Changes lib fuel depth i p := by
  constructor
  · intro ev k d post event link height exec
    exact (ok.frame exec).clear
  intro ev event dest flag ret
  obtain ⟨valid,quiet⟩ := ok.foreign _ _ _ _ _ _ _ ret
  exact ⟨valid.plain,quiet⟩

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
