module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortCalls

@[expose] public section
/-! Exact public success if and only if the selected child returns Ok with the same final state and enough fuel for both wrapper blocks. -/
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
open HayateRustUllbcRelocate (value push)
namespace Port

/-- Complete evaluation with too little fuel always stops. Otherwise
the two public blocks charge exactly two visits, independently of the
budget used to evaluate the child. -/
theorem ran (lib : Imports S) (fuel depth visits : Nat) (s : Surface) (n : Nat)
    (mem : Heap) (x : S) :
    run (handler lib fuel depth) lib.cleanup (rootId s) visits (some 0) (initial s n mem) x =
      if 2 ≤ visits then
        (verify lib fuel depth s n x mem).map fun r =>
          (retired (assigned (initial s n mem) r.1.value),r.2)
      else none := by
  obtain ⟨src,last,_⟩ := layout s
  cases visits with
  | zero => rfl
  | succ t =>
    rw [run,src,Option.bind_eq_bind,Option.bind_some,start]
    cases h : verify lib fuel depth s n x mem with
    | none => split <;> rfl
    | some pair =>
      obtain ⟨ans,z⟩ := pair
      have ok := (ordinary h).1
      cases t with
      | zero => rfl
      | succ t =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,
          ite_eq_left (show 2 ≤ t+1+1 by omega)]
        rw [run,last,Option.bind_eq_bind,Option.bind_some,finished _ _ _ _ _ ok]
        simp only [Option.bind_eq_bind,Option.bind_some,run]

theorem accepted :
    children lib fuel (depth+1) (rootId s) x mem (arguments s n) = some (success,y) ↔
      2 ≤ fuel ∧ verify lib fuel depth s n x mem = some (success,y) := by
  rw [child_iff]
  constructor
  · rintro ⟨post,frame⟩
    have ok := frame.ran
    change run _ _ _ _ _ (initial s n mem) x = _ at ok
    rw [ran] at ok
    split at ok
    · rename_i enough
      obtain ⟨⟨⟨v,cs⟩,z⟩,child,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have val := (returned s n mem v).mp frame.returned
      have clean : cs = [] := (ordinary child).2
      cases clean
      cases val
      exact ⟨enough,child⟩
    contradiction
  rintro ⟨enough,child⟩
  refine ⟨_,top s,by rw [(arity s).1];rfl,?_,(returned s n mem _).mpr rfl⟩
  change run _ _ _ _ _ (initial s n mem) x = _
  rw [ran,ite_eq_left enough,child]
  rfl

theorem frame (ok : children lib fuel (depth+1) (rootId s) x mem (arguments s n) =
    some (success,y)) :
    ∃ d post, depth = d+1 ∧
      Frame lib fuel d s.id x (initial s n mem) (forwarded s n) post success y ∧
      passed s.id post := by
  have child := (accepted.mp ok).2
  cases depth with
  | zero => contradiction
  | succ d =>
    obtain ⟨post,body⟩ := child_iff.mp child
    refine ⟨_,_,rfl,body,fun _ => ?_⟩
    rw [←preserved_tag body.returned]
    rfl

theorem run_root (laws : view.Local lib m fx)
    (ok : children lib fuel depth (rootId s) x mem (arguments s n) = some (success,y))
    (rep : view.represents (rootId s) x mem (arguments s n) success y a) :
    Run library m fx (.body (rootId s)) a x y := by
  cases depth with
  | zero => contradiction
  | succ _ =>
    obtain ⟨post,entry⟩ := child_iff.mp ok
    apply laws.run entry _ rep
    intro _
    rw [←preserved_tag entry.returned]
    rfl

theorem run_inner (laws : view.Local lib m fx)
    (ok : children lib fuel depth (rootId s) x mem (arguments s n) = some (success,y))
    (rep : view.represents s.id x (initial s n mem) (forwarded s n) success y a) :
    Run library m fx (.body s.id) a x y := by
  cases depth with
  | zero => contradiction
  | succ _ =>
    obtain ⟨_,_,_,body,ret⟩ := frame ok
    exact laws.run body ret rep

end Port

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
