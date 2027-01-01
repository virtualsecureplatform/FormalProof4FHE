module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsMoves

@[expose] public section
/-! Read a reborrow independently of surrounding assignments. -/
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

/-- Check the prefix and suffix around the instructions defining an
argument. No hypotheses are needed about moves outside their footprint. -/
def apart (i j lo len src dst : Nat) :=
  (source i j).any fun b =>
    (b.body.take lo).all (Scratch.operation [src]) &&
    ((b.body.drop lo).drop len).all (Scratch.operation [dst])

def readPart (i j lo len d : Nat) (mem : Heap) : Option Datum := do
  let b ← source i j
  let last ← localSteps ((b.body.drop lo).take len) mem
  return last (.localSlot d)

theorem Locals.extract {lo len src dst : Nat}
    (ok : Locals i j mem after) (arg : mem (.localSlot src) = v)
    (safe : apart i j lo len src dst = true)
    (result : ∀ m : Heap, m (.localSlot src) = v → readPart i j lo len dst m = some val) :
    after (.localSlot dst) = val := by
  obtain ⟨b,found,steps⟩ := ok
  simp only [apart,found,Option.any_some,Bool.and_eq_true] at safe
  obtain ⟨left,init,rest⟩ := Scratch.splitSteps (n := lo) steps
  obtain ⟨right,selected,tail⟩ := Scratch.splitSteps (n := len) rest
  have live := ((Scratch.locals_kept init safe.1).slot_eq (List.mem_singleton_self _)).trans arg
  specialize result left live
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at result
  exact ((Scratch.locals_kept tail safe.2).slot_eq (List.mem_singleton_self _)).trans result

theorem Locals.kept (ok : Locals i j mem after)
    (safe : (source i j).any (fun b => b.body.all (Scratch.operation keep)) = true) :
    Wiring.Kept keep mem after := by
  obtain ⟨b,found,steps⟩ := ok
  simp only [found,Option.any_some] at safe
  exact Scratch.locals_kept steps safe

def reborrow (src dst a b c d : Nat) : HayateRustUllbc.Step :=
  .assign (.slot dst d) (.ref .shared (.deref (.slot src a) b)
    (.copy (.metadata (.slot src a) c)))

theorem slice_borrow {src dst : Nat} (a b c d : Nat)
    (arg : mem (.localSlot src) = .pointer a₀ (some k)) :
    (localSteps [reborrow src dst a b c d] mem).map (fun m => m (.localSlot dst)) =
      some (.pointer a₀ (some k)) := by
  let ptr := Datum.pointer a₀ (some k)
  have h : borrow mem (.deref (.slot src a) b) (.copy (.metadata (.slot src a) c)) =
      some (ptr,mem) := by
    simp only [borrow,address,Option.bind_eq_bind,Option.bind_some,Addr.load,arg,
      Datum.present,Datum.target,take,operand,HayateRustUllbcHeap.read,pure,Datum.metadata,
      ite_eq_left (le_refl k)]
    rfl
  simp only [localSteps,reborrow,step,MachineCode.evaluate,h,Option.bind_eq_bind,
    Option.bind_some,write,address,store,Option.map_some,root_eq]
  rfl

theorem Locals.slice {lo src dst a b c e : Nat} (ok : Locals i j mem after)
    (arg : mem (.localSlot src) = .pointer a₀ (some k))
    (safe : apart i j lo 1 src dst = true)
    (instruction : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [reborrow src dst a b c e]) :
    after (.localSlot dst) = .pointer a₀ (some k) := by
  apply ok.extract arg safe
  intro m live
  obtain ⟨raw,found,_⟩ := ok
  rw [found,Option.map_some,Option.some.injEq] at instruction
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,instruction]
  have h := slice_borrow (dst := dst) a b c e live
  cases eq : localSteps [reborrow src dst a b c e] m <;> rw [eq] at h <;> exact h

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
