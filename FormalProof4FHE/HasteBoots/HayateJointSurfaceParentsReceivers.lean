module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsLoans

@[expose] public section
/-! Recover immediate, delayed and captured mutable references. -/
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
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}

def localPointer (d : Nat) := Datum.pointer (.root (.localSlot d)) none

theorem Locals.set (ok : Locals i j mem after)
    (safe : apart i j idx len 2 d = true)
    (result : ∀ m : Heap, readPart i j idx len d m = some v) :
    after (.localSlot d) = v :=
  ok.extract (v := mem (.localSlot 2)) rfl safe (fun m _ => result m)

theorem immediate (tr : Transition lib i j mem after)
    (site : mutableAt i j = some [.arg n]) (moves : carries i j n d = true)
    (localOnly : keeps [1,2,4] i j = true) (dest : protectedDest i j = true)
    (separated : apart i j idx 2 2 d = true)
    (valueAt : ∀ m : Heap, readPart i j idx 2 d m = some (localPointer target))
    (safe : scratchSlot target = true) : Wiring.Kept [1,2,4] mem after :=
  loan_at tr site moves localOnly dest (fun _ b => b.set separated valueAt) safe

theorem delayed (before : Before lib i j m₀ mem) (tr : Transition lib i j mem after)
    (safe : Foreign lib) (cert : uniqueFrom i back = true) (top : i < count)
    (steps : segment back (srcPC :: pcs).reverse j srcPC = true)
    (separated : apart i srcPC idx 2 2 d = true)
    (valueAt : ∀ m : Heap, readPart i srcPC idx 2 d m = some (localPointer target))
    (stable : later [d] i srcPC = true)
    (tail : pcs.all (preserves [d] i) = true)
    (locals : (source i j).any (fun b => b.body.all (operation [d])) = true)
    (site : mutableAt i j = some [.arg n]) (moves : carries i j n d = true)
    (localOnly : keeps [1,2,4] i j = true) (dest : protectedDest i j = true)
    (away : scratchSlot target = true) : Wiring.Kept [1,2,4] mem after := by
  obtain ⟨start,_,path⟩ := before.segment cert top steps
  obtain ⟨mid,first,rest⟩ := path.uncons
  obtain ⟨localEnd,body,exited⟩ := transfer first safe stable
  have carried := exited.trans (walk_kept rest safe tail)
  apply loan_at tr site moves localOnly dest _ away
  intro _ current
  exact ((carried.trans (current.kept locals)).slot_eq (List.mem_singleton_self _)).trans
    (body.set separated valueAt)

/-- The gate visitor receives a mutable closure. Its second loan points to
the transcript in field zero of the closure itself. -/
theorem closure (tr : Transition lib fused.id 267 mem after) : Wiring.Kept [1,2,4] mem after := by
  let loans : List Path := [.arg 3,.field (.deref (.arg 3)) (.adt 211 none) 0]
  apply private_kept (loans := loans) tr rfl rfl rfl
  intro mid taken values prep p member
  have direct : mid (.localSlot 366) = localPointer 368 :=
    prep.body.set (idx := 40) (len := 2) rfl (fun _ => rfl)
  have captured : mid (.localSlot 368) =
      .data 211 none [localPointer 145,localPointer 68] :=
    prep.body.set (idx := 34) (len := 4) rfl (fun _ => rfl)
  rcases List.mem_cons.mp member with rfl | tail
  · exact prep.direct (d := 366) (target := 368) rfl direct rfl
  cases List.mem_singleton.mp tail
  have cell := ((prep.hold [368] rfl).slot_eq (by decide)).trans captured
  have arg := (prep.argument 3 366 rfl).trans (congrArg some direct)
  refine ⟨145,?_,rfl⟩
  simp only [follow,arg,localPointer,Datum.present,Datum.target,Addr.load,
    cell,Option.bind_eq_bind,Option.bind_some]
  rfl

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
