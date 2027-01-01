module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsAllocation

@[expose] public section
/-! Check the target of the indirect initialization after the Rust pointer cast. -/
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

/-- The cast is immediately followed by the indirect assignment. Check
that no other step consumes the protected slots or the cast result. -/
def boxSteps (j idx src d : Nat) :=
  (source prefixed.id j).any fun b =>
    (b.body.take idx).all (operation [1,2,4,src]) &&
    ((b.body.drop idx).take 1).all (operation [1,2,4]) &&
    match (b.body.drop idx).drop 1 with
    | .assign _ rhs :: tail => Scratch.inputs [1,2,4,d] rhs && tail.all (operation [1,2,4])
    | _ => false

def placeAt (j idx : Nat) (mem : Heap) : Option Root := do
  let b ← source prefixed.id j
  let .assign dst _ :: _ := (b.body.drop idx).drop 1 | none
  HayateRustUllbcEffects.base (← address mem dst)

theorem box_initialized {src : Nat} (safe : Foreign lib)
    (tr : Transition lib prefixed.id j mem after) (current : Existing m₀ mem)
    (pointer : mem (.localSlot src) = v) (empty : m₀ (.allocation ℓ) = .vacant)
    (check : boxSteps j idx src d = true) (endCall : later [1,2,4] prefixed.id j = true)
    (cast : ∀ m : Heap, m (.localSlot src) = v →
      readPart prefixed.id j idx 1 d m = some (.pointer (atCell ℓ) none))
    (site : ∀ m : Heap, m (.localSlot d) = .pointer (atCell ℓ) none →
      placeAt j idx m = some (.allocation ℓ)) : Existing m₀ after := by
  obtain ⟨mid,⟨b,found,steps⟩,tail⟩ := transfer tr safe endCall
  simp only [boxSteps,found,Option.any_some,Bool.and_eq_true] at check
  obtain ⟨beginCast,init,rest⟩ := Scratch.splitSteps (n := idx) steps
  obtain ⟨endCast,selected,more⟩ := Scratch.splitSteps (n := 1) rest
  obtain ⟨⟨start,body⟩,check⟩ := check
  have kept := Scratch.locals_kept init start
  have prior := (current.thenKept (kept.thin (by simp))).thenKept
    (Scratch.locals_kept selected body)
  specialize cast beginCast ((kept.slot_eq (by simp)).trans pointer)
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at cast
  split at check <;> try contradiction
  rename_i dst rhs rest eq
  rw [eq] at more
  obtain ⟨afterWrite,assign,last⟩ := local_steps more
  rw [MachineCode.step] at assign
  obtain ⟨⟨val,m⟩,eval,wrote⟩ := Option.bind_eq_some_iff.mp assign
  obtain ⟨inputs,skip⟩ := Bool.and_eq_true_iff.mp check
  have hold := Scratch.eval_kept eval inputs
  have now := prior.thenKept (hold.thin (by simp))
  specialize site m ((hold.slot_eq (by simp)).trans cast)
  dsimp only at wrote
  rw [HayateRustUllbcStore.write] at wrote
  obtain ⟨loc,atLoc,stored⟩ := Option.bind_eq_some_iff.mp wrote
  simp only [placeAt,found,Option.bind_eq_bind,Option.bind_some,eq,atLoc] at site
  exact (now.store empty site stored).thenKept ((Scratch.locals_kept last skip).trans tail)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
