module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceEncoding

@[expose] public section
/-! Lift local memory and operand facts to the recursive MIR execution. Every needed private success follows by decreasing the actual stack depth. -/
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

namespace View
variable (view : View α S) (lib : Imports S) (m : Model α) (fx : Effects α S)

/-- The extra level counts primitive calls even in the final private frame. -/
def proven (fuel depth : Nat) : Prop :=
  ∀ i x mem xs post ans y a, Frame lib fuel depth i x mem xs post ans y →
    passed i post → view.represents i x mem xs ans y a →
    Executes methods library m fx (depth+2) (.body i) a x y

variable {view lib m fx}

theorem nested (ok : p.Valid (handler lib fuel depth) lib.cleanup i) (top : i < count)
    (smaller : ∀ d, depth = d+1 → view.proven lib m fx fuel d)
    (exec : Execute (methods i) m a (view.requests m fx p)
      reg p.start (p.notes i (view.point i a p)) p.stop reg') :
    Execute (methods i) m a (Executes methods library m fx (depth+1))
      reg p.start (p.notes i (view.point i a p)) p.stop reg' := by
  apply transfer exec
  intro ref data visit represented
  cases siteAt : ((methods i).sites ref.letter).target with
  | foreign name =>
    rw [siteAt] at represented
    exact represented
  | body k =>
    obtain ⟨ev,d,post,event,same,eq,frame,ret⟩ := ok.nested top siteAt visit
    rw [siteAt,same] at represented
    rw [same]
    have concrete := represented.2.2 ev event
    have run := smaller d eq _ _ _ _ _ _ _ _ frame ret concrete
    rw [eq]
    exact run

theorem along (laws : view.Local lib m fx)
    (ok : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (top : i < count) (smaller : ∀ d, depth = d+1 → view.proven lib m fx fuel d)
    (inv : view.invariant i a base pc mem x reg log) :
    let all := journal i (view.point i a) ps
    (∀ p ∈ ps, safeReceipt p.event) ∧ ∃ reg',
      Execute (methods i) m a (Executes methods library m fx (depth+1)) reg x all y reg' ∧
      view.invariant i a base none post y reg' (log ++ events all) := by
  induction ok generalizing reg log with
  | done =>
    refine ⟨?_,reg,.done _ _,?_⟩
    · intro p h; cases h
    simpa only [journal,List.flatMap_nil,events,List.append_nil] using inv
  | @cons p ps valid rest ih =>
    obtain ⟨safe,mid,step,after⟩ := laws.advance fuel depth i a base p top valid reg log inv
    obtain ⟨safe',reg',tail,final⟩ := ih after
    refine ⟨?_,reg',extend (nested valid top smaller step) tail,?_⟩
    · intro other h
      rcases List.mem_cons.mp h with rfl|mem
      · exact safe
      exact safe' other mem
    simpa only [journal,List.flatMap_cons,events,List.flatMap_append,List.append_assoc] using final

theorem Local.frames (laws : view.Local lib m fx) (fuel depth : Nat) :
    view.proven lib m fx fuel depth := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro i x mem xs post ans y a frame ret rep
    have beginAt := laws.enter _ _ _ _ _ _ _ _ _ _ frame ret rep
    obtain ⟨ps,exec,_⟩ := frame.trace
    obtain ⟨safe,reg,executed,last⟩ :=
      along laws exec frame.top (fun d eq => ih d (by omega)) beginAt
    have walk := frame.walk laws.cleanup ret exec safe (view.point i a)
    obtain ⟨primitive,region⟩ := laws.finish _ _ _ _ _ _ _ _ _ _ _ _ frame ret rep last
    exact ⟨primitive,_,_,reg,walk,executed,region⟩

theorem Local.normal (laws : view.Local lib m fx)
    (frame : Frame lib fuel depth i x mem xs post ans y)
    (ret : passed i post) (rep : view.represents i x mem xs ans y a) :
    Normal methods library m fx (.body i) a x y :=
  ⟨depth+2,laws.frames fuel depth _ _ _ _ _ _ _ _ frame ret rep⟩

theorem Local.run (laws : view.Local lib m fx)
    (frame : Frame lib fuel depth i x mem xs post ans y)
    (ret : passed i post) (rep : view.represents i x mem xs ans y a) :
    Run library m fx (.body i) a x y :=
  MachineCode.normal (laws.normal frame ret rep)

end View

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
