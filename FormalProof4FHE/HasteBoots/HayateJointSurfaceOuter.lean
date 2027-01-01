module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceVisits

@[expose] public section
/-! Discharge the projected public wrapper using the exact four forwarded arguments and the successful inner frame. -/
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
namespace Port

open HayateRustFlow (Accepts Path)
open MachineCode.Blocks (Correspondence)

/-- The public forwarding body visits its sole callee, and its final
guard checks the same destination tag. -/
def line (a : Call α) (x y : S) : Line α S := ⟨1,true,⟨a,x,y⟩⟩

theorem order (s : Surface) :
    Accepts ((library (rootId s)).active m a (fun _ => a.out)) [line a x y] := by
  have code : (library (rootId s)).active m a (fun _ => a.out) =
      [⟨1,.unknown 0,4⟩,⟨4,.call 1 0,3⟩,⟨3,.guard 0 true,0⟩] := by
    cases s <;> rfl
  rw [code]
  refine ⟨fun _ => false,?_⟩
  let d : HayateRustRun.Span α S := ⟨a,x,y⟩
  refine Path.step (e := ⟨1,.unknown 0,4⟩) (t := [line a x y]) false d
    List.mem_cons_self trivial ?_
  refine Path.step (e := ⟨4,.call 1 0,3⟩) (t := []) true d
    (List.mem_cons_of_mem _ List.mem_cons_self) trivial ?_
  exact Path.step (e := ⟨3,.guard 0 true,0⟩) (t := []) true d
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (.halt _)

theorem wrap (body : Run library m fx (.body s.id) a x y)
    (result : m.primitive (library (rootId s)).name a)
    (whole : fx.region (library (rootId s)) a x y [line a x y]) :
    Run library m fx (.body (rootId s)) a x y := by
  refine .frame (fun _ => a.out) [line a x y] result whole (order s)
    (.cons _ _ _ (.nil _)) ?_ ?_
  · intro e h _
    cases List.mem_singleton.mp h
    cases s <;> exact ⟨rfl,trivial,rfl,rfl,rfl,rfl,trivial⟩
  intro e h _
  cases List.mem_singleton.mp h
  cases s <;> exact body

theorem verified_child (laws : Correspondence view lib m fx)
    (ok : children lib fuel depth (rootId s) x mem (arguments s n) = some (success,y))
    (rep : view.represents s.id x (initial s n mem) (forwarded s n) success y a) :
    Run library m fx (.body s.id) a x y := by
  cases depth with
  | zero => contradiction
  | succ _ =>
    obtain ⟨_,_,_,body,ret⟩ := frame ok
    exact laws.run body ret rep

theorem forward (laws : Correspondence view lib m fx)
    (ok : children lib fuel depth (rootId s) x mem (arguments s n) = some (success,y))
    (rep : view.represents s.id x (initial s n mem) (forwarded s n) success y a)
    (result : m.primitive (library (rootId s)).name a)
    (whole : fx.region (library (rootId s)) a x y [line a x y]) :
    Run library m fx (.body (rootId s)) a x y :=
  wrap (verified_child laws ok rep) result whole

end Port

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
