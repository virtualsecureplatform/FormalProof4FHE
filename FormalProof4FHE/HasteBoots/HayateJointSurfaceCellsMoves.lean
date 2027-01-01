module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsHost

@[expose] public section
/-! Control values across moves, relocations and call preparation. -/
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

/-- A callee's locals are private. An already existing scalar or
discriminant in any other cell may be cleared, but cannot be forged. -/
def Preserves (mem after : Heap) :=
  ∀ loc, HayateRustUllbcRelocate.outer loc = true → ∀ n, tagOrBits (after loc) = some n → tagOrBits (mem loc) = some n

theorem Preserves.refl (mem : Heap) : Preserves mem mem := fun _ _ _ e => e

theorem Preserves.trans (one : Preserves mem after) (two : Preserves after post) :
    Preserves mem post := fun r ok n seen => one r ok n (two r ok n seen)

theorem local_write (d : Nat) (v : Datum) :
    Preserves mem (replace mem (.localSlot d) v) := by
  intro loc outside n h
  have ne : loc ≠ .localSlot d := fun eq => by subst loc;contradiction
  rwa [away ne] at h

/-- Resolve changes against the incoming argument list. A whole-cell
update must either be untagged or carry its original control value. -/
def Admissible (mem : Heap) (xs : List Datum) (cs : List Change) :=
  ∀ loc, Restores loc mem xs cs

theorem Admissible.plain (safe : Admissible mem xs cs) : Plain mem xs cs :=
  fun c h d => safe (.localSlot d) c h

theorem Admissible.preserves (safe : Admissible mem xs cs)
    (ok : effects mem xs cs = some after) : Preserves mem after :=
  fun loc _ => cell_changes loc (safe loc) (fun _ e => e) ok

theorem untagged (ok : ∀ c ∈ cs, tagOrBits (writes c) = none) :
    Admissible mem xs cs := by
  intro loc c h _ n seen
  rw [ok c h] at seen
  contradiction

theorem empty : Admissible mem xs [] := untagged (by simp)

theorem one (ok : tagOrBits (writes c) = none) : Admissible mem xs [c] :=
  untagged (by simpa only [List.mem_singleton,forall_eq] using ok)

theorem moved (ok : take mem arg = some (v,after)) : Preserves mem after := by
  cases arg with
  | move p =>
    rw [take] at ok
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,changed,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨addr,_,wrote⟩ := Option.bind_eq_some_iff.mp changed
    exact fun loc _ => cell_store loc wrote (by intros;contradiction)
  | copy p =>
    obtain ⟨rfl,_⟩ := HayateRustUllbcMove.copied ok
    exact .refl _
  | lit val t =>
    cases ok
    exact .refl _

theorem movedAll (ok : takeAll mem args = some (xs,after)) : Preserves mem after := by
  induction args generalizing xs mem with
  | nil =>
    cases ok
    exact .refl _
  | cons x rest ih =>
    obtain ⟨v,t,ys,head,tail,_⟩ := HayateRustUllbcMove.cons ok
    exact (moved head).trans (ih tail)

theorem prepared (got : prepare mem inv = some (req,after)) : Preserves mem after := by
  obtain ⟨_,_,cur,func,args⟩ := HayateRustUllbcCall.prepared got
  refine Preserves.trans ?_ (movedAll args)
  cases req
  cases e : inv.func <;> rw [e,resolve] at func <;> try cases func;exact .refl _
  obtain ⟨⟨v,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp func
  cases v <;> try contradiction
  cases eq
  exact moved got

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
