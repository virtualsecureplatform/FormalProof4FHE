module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsReach

@[expose] public section
/-! Recover moved arguments independently from live caller slots. -/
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

/-- Record the argument's source slot only if preceding moves preserve it. -/
def comesFrom (d : Nat) : List HayateRustUllbc.Operand → Nat → Bool
  | .move (.slot r _) :: _,0 => d == r
  | hd :: tail,n+1 => Scratch.allowed [d] hd && comesFrom d tail n
  | _,_ => false

theorem moved_slot (run : takeAll mem args = some (xs,after))
    (hit : comesFrom d args n = true) : xs[n]? = some (mem (.localSlot d)) := by
  induction n generalizing args xs mem with
  | zero =>
    unfold comesFrom at hit
    split at hit <;> try contradiction
    obtain rfl := beq_iff_eq.mp hit
    obtain ⟨v,next,rest,first,_,rfl⟩ := HayateRustUllbcMove.cons run
    exact congrArg some (present (HayateRustUllbcMove.original first)).symm
  | succ n ih =>
    cases args with
    | nil => contradiction
    | cons hd tail =>
      rw [comesFrom] at hit
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
      obtain ⟨v,next,rest,first,more,rfl⟩ := HayateRustUllbcMove.cons run
      exact (ih more right).trans (congrArg some
        ((Scratch.take_kept first left).slot_eq (List.mem_singleton_self d)))

def carries (i j n d : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => Scratch.direct inv.func && comesFrom d inv.args n
    | _ => false

def keeps (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => b.body.all (Scratch.operation keep) &&
    match b.exit with
    | .call inv .. => Scratch.direct inv.func && inv.args.all (Scratch.allowed keep)
    | _ => false

def Locals (i j : Nat) (mem middle : Heap) :=
  ∃ raw, source i j = some raw ∧ localSteps raw.body mem = some middle

/-- Read each live argument independently without computing unrelated
operands. The relocation is the evaluator's own frame-entry renaming. -/
theorem Sends.unpack (ok : Sends i j k mem after) (safe : keeps keep i j = true) :
    ∃ middle taken xs, Locals i j mem middle ∧ Wiring.Kept keep mem taken ∧
      after = enter k taken xs ∧
      ∀ n d, carries i j n d = true →
        after (.localSlot (n+1)) = value push (middle (.localSlot d)) := by
  obtain ⟨raw,inv,d,u,mid,req,taken,hit,exit,localRun,called,arity,rfl⟩ := ok
  simp only [keeps,hit,Option.any_some,exit,Bool.and_eq_true] at safe
  have prev := Scratch.locals_kept localRun safe.1
  have next := Scratch.prepared_kept called safe.2.1 safe.2.2
  refine ⟨mid,taken,req.values,⟨raw,hit,localRun⟩,prev.trans next,rfl,?_⟩
  intro n r slot
  simp only [carries,hit,Option.any_some,exit,Bool.and_eq_true] at slot
  obtain ⟨_,_,current,resolved,moved⟩ := HayateRustUllbcCall.prepared called
  have dir := slot.1
  cases eq : inv.func <;> rw [eq] at resolved dir <;> try contradiction
  have same := (Prod.mk.inj (Option.some.inj resolved)).2
  rw [←same] at moved
  exact MachineCode.arg arity (moved_slot moved slot.2)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
