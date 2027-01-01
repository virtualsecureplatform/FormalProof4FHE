module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsExisting

@[expose] public section
/-! Derive freshness from the evaluator's checked allocation effect. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}

/-- The two projections read by the Rust casts. No constraint is made
on the allocator fields or the initial contents of the fresh cell. -/
def handle (outerTy ptrTy ℓ : Nat) (extra fields : List Datum) :=
  Datum.data outerTy none
    (.data ptrTy none (.pointer (atCell ℓ) none :: extra) :: fields)

def BoxReply (outerTy ptrTy : Nat) (ans : Reply) :=
  ∃ ℓ v extra fields, ans.changes = [.allocate ℓ v] ∧
    ans.value = handle outerTy ptrTy ℓ extra fields

structure Boxes (lib : Imports S) : Prop where
  first : ∀ x mem req ans y, req.func = .direct 607 →
    lib.foreign prefixed.id 454 x mem req = some (ans,y) → BoxReply 414 428 ans
  second : ∀ x mem req ans y, req.func = .direct 612 →
    lib.foreign prefixed.id 498 x mem req = some (ans,y) → BoxReply 416 433 ans

def Fresh (mem after : Heap) (d outerTy ptrTy : Nat) :=
  ∃ ℓ extra fields, mem (.allocation ℓ) = .vacant ∧
    after (.localSlot d) = handle outerTy ptrTy ℓ extra fields

theorem new_cell (ok : effects mem xs [.allocate ℓ v] = some after) :
    mem (.allocation ℓ) = .vacant ∧ after = replace mem (.allocation ℓ) v := by
  simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,destination,
    Option.bind_eq_bind,Option.bind_some] at ok
  cases loc : mem (.allocation ℓ) <;> rw [loc] at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl⟩

theorem box_created {decl : Nat} (tr : Transition lib i j mem after)
    (before : Existing m₀ mem) (site : producer i j = some (d,decl))
    (locals : keeps [1,2,4] i j = true) (away : d ∉ [1,2,4])
    (built : ∀ x mem req ans y, req.func = .direct decl →
      lib.foreign i j x mem req = some (ans,y) → BoxReply outerTy ptrTy ans) :
    Existing m₀ after ∧ Fresh m₀ after d outerTy ptrTy := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  obtain ⟨r,event,name,run,assigned,slot⟩ := produced site valid rfl
  obtain ⟨ℓ,v,extra,fields,changes,returned⟩ := built _ _ _ _ _ name run
  have seen := valid.called
  rw [event] at seen
  obtain ⟨⟨_,_,term⟩,call⟩ := seen.visible
  simp only [keeps,valid.hit,Option.any_some,term,Bool.and_eq_true] at locals
  have prior := before.thenKept ((Scratch.locals_kept valid.localRun locals.1).trans
    (prepared_kept call.prepared locals.2.1 locals.2.2))
  have effect := call.changed
  rw [changes] at effect
  obtain ⟨empty,written⟩ := new_cell effect
  have fresh := prior.fresh empty
  refine ⟨?_,ℓ,extra,fields,fresh,slot.trans returned⟩
  rw [assigned,written]
  have new : Existing m₀ (replace r.taken (.allocation ℓ) v) :=
    prior.store (a₀ := atCell ℓ) (v := v) fresh rfl rfl
  exact new.thenKept ((unchanged [1,2,4] _).write _ away)

theorem first_box (boxes : Boxes lib) (before : Existing m₀ mem)
    (tr : Transition lib prefixed.id 454 mem after) :
    Existing m₀ after ∧ Fresh m₀ after 523 414 428 :=
  box_created tr before rfl rfl (by decide) boxes.first

theorem second_box (boxes : Boxes lib) (before : Existing m₀ mem)
    (tr : Transition lib prefixed.id 498 mem after) :
    Existing m₀ after ∧ Fresh m₀ after 533 416 433 :=
  box_created tr before rfl rfl (by decide) boxes.second

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
