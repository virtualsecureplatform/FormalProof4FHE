module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSlotChecks

@[expose] public section
/-! Extract typed runs from successful raw frames via checks only on the visited Rust call and operand slots. -/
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
variable {gs : List Guard} {span : HayateRustRun.Span α S}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcRelocate (push)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path}

def visits (view : View α S) (lib : Imports S) (m : Model α) (fx : Effects α S)
    (fuel depth i : Nat) (a : Call α) (reg : Journal α) (ps : List (Passage S)) :=
  ∀ pre p rest, ps = pre ++ p :: rest →
    Visited view lib m fx fuel depth i a p (scan (methods i) reg (journal i (view.point i a) pre))

theorem first (ok : visits view lib m fx fuel depth i a reg (p :: ps)) :
    Visited view lib m fx fuel depth i a p reg :=
  ok [] p ps rfl

theorem later (ok : visits view lib m fx fuel depth i a reg (p :: ps)) :
    visits view lib m fx fuel depth i a
      (scan (methods i) reg (p.notes i (view.point i a p))) ps := by
  intro pre cur rest eq
  have front := ok (p::pre) cur rest (by rw [eq,List.cons_append])
  rw [journal,List.flatMap_cons,scan_append] at front
  exact front

theorem path (exec : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (top : i < count)
    (smaller : ∀ d, depth = d+1 → view.proven lib m fx fuel d)
    (ok : visits view lib m fx fuel depth i a reg ps) :
    let instr := journal i (view.point i a) ps
    (∀ p ∈ ps, safeReceipt p.event) ∧
      Execute (methods i) m a (Executes methods library m fx (depth+1))
        reg x instr y (scan (methods i) reg instr) := by
  induction exec generalizing reg with
  | done => exact ⟨(fun _ h => by cases h),.done _ _⟩
  | @cons p ps valid _ ih =>
    obtain ⟨safe,step⟩ := (first ok).checked top valid
    obtain ⟨tail,last⟩ := ih (later ok)
    refine ⟨?_,?_⟩
    · intro cur h
      rcases List.mem_cons.mp h with rfl|mem
      · exact safe
      exact tail cur mem
    simp only [journal,List.flatMap_cons,scan_append]
    exact extend (View.nested valid top smaller step) last

/-- Scope the data correspondence to the actual path of a successful
frame. The prefix and journal are computed from Rust. No entry or exit
invariant is required. -/
structure Correspondence (view : View α S) (lib : Imports S) (m : Model α)
    (fx : Effects α S) : Prop where
  cleanup : DropSafe lib.cleanup
  slots : ∀ fuel depth i x mem xs post ans y a ps,
    Frame lib fuel depth i x mem xs post ans y → passed i post →
    view.represents i x mem xs ans y a →
    Execution (handler lib fuel depth) lib.cleanup i post y (some 0) (enter i mem xs) x ps →
    visits view lib m fx fuel depth i a (fun _ => none) ps
  returned : ∀ fuel depth i x mem xs post ans y a ps,
    Frame lib fuel depth i x mem xs post ans y → passed i post →
    view.represents i x mem xs ans y a →
    Execution (handler lib fuel depth) lib.cleanup i post y (some 0) (enter i mem xs) x ps →
    m.primitive (library i).name a ∧
      fx.region (library i) a x y (events (journal i (view.point i a) ps))

theorem Correspondence.frames (ok : Correspondence view lib m fx) (fuel depth : Nat) :
    view.proven lib m fx fuel depth := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro i x mem xs post ans y a frame ret rep
    obtain ⟨ps,exec,_⟩ := frame.trace
    have slots := ok.slots _ _ _ _ _ _ _ _ _ _ _ frame ret rep exec
    obtain ⟨safe,call⟩ := path exec frame.top (fun d eq => ih d (by omega)) slots
    have walk := frame.walk ok.cleanup ret exec safe (view.point i a)
    obtain ⟨primitive,region⟩ := ok.returned _ _ _ _ _ _ _ _ _ _ _ frame ret rep exec
    exact ⟨primitive,_,_,_,walk,call,region⟩

theorem Correspondence.run (ok : Correspondence view lib m fx)
    (frame : Frame lib fuel depth i x mem xs post ans y)
    (ret : passed i post) (rep : view.represents i x mem xs ans y a) :
    Run library m fx (.body i) a x y :=
  MachineCode.normal ⟨depth+2,ok.frames fuel depth _ _ _ _ _ _ _ _ frame ret rep⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
