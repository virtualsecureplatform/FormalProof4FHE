module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsMutable

@[expose] public section
/-! Derive the private-call footprint from the actual return write-back list. -/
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

theorem private_effect (target : route i j inv.func = some k)
    (ok : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y)
    (loan : ∀ p ∈ paths k, contained current req.values p) :
    Wiring.Kept [1,2,4] current updated := by
  have call := ok.called
  rw [handler,dispatch,resolved i j ok.prepared,target] at call
  cases depth with
  | zero => contradiction
  | succ d =>
    obtain ⟨post,frame⟩ := child_iff.mp call
    have changed := local_loans (reply_iff.mp frame.returned).2 loan
    exact local_effects ok.changed changed rfl

/-- The local computation, moves, mutable exports and assignment of the
result all respect the protected slots and allocations. -/
theorem private_kept (tr : Transition lib i j mem after)
    (site : mutableAt i j = some loans)
    (localOnly : keeps [1,2,4] i j = true) (dest : protectedDest i j = true)
    (valid : ∀ mid taken values, Prepared i j mem mid taken values →
      ∀ p ∈ loans, contained taken values p) : Wiring.Kept [1,2,4] mem after := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := tr
  simp only [mutableAt,ok.hit,Option.bind_eq_bind,Option.bind_some] at site
  have run := ok.called
  cases ev : p.event with
  | none =>
    rw [ev] at run
    have quiet := run.absent.1
    cases last : p.raw.exit <;> rw [last] at quiet site <;> contradiction
  | some r =>
    rw [ev] at run
    obtain ⟨⟨_,_,last⟩,call⟩ := run.visible
    simp only [keeps,protectedDest,ok.hit,Option.any_some,last,Bool.and_eq_true] at localOnly dest
    simp only [last,pure] at site
    obtain ⟨k,target,eq⟩ := Option.bind_eq_some_iff.mp site
    cases eq
    have args := prepared ok.hit last ok.localRun call.prepared
    have prior := (Scratch.locals_kept ok.localRun localOnly.1).trans
      (prepared_kept call.prepared localOnly.2.1 localOnly.2.2)
    have effects := private_effect target call (valid _ _ _ args)
    have leaveEq := ok.leaves
    rw [last,leave] at leaveEq
    rw [←(Prod.mk.inj (Option.some.inj leaveEq)).2]
    exact (prior.trans effects).trans (write_kept call.placed dest)

theorem Prepared.direct (prep : Prepared i j mem m₀ m₁ xs)
    (source : carries i j n d = true)
    (ptr : m₀ (.localSlot d) = .pointer (.root (.localSlot target)) none)
    (safe : scratchSlot target = true) : contained m₁ xs (.arg n) := by
  refine ⟨target,?_,safe⟩
  rw [follow,prep.argument n d source,ptr]
  rfl

theorem loan_at (tr : Transition lib i j mem after)
    (site : mutableAt i j = some [.arg n]) (moves : carries i j n d = true)
    (localOnly : keeps [1,2,4] i j = true) (dest : protectedDest i j = true)
    (source : ∀ mid, Locals i j mem mid →
      mid (.localSlot d) = .pointer (.root (.localSlot target)) none)
    (safe : scratchSlot target = true) : Wiring.Kept [1,2,4] mem after := by
  refine private_kept tr site localOnly dest ?_
  intro mid taken values prep p member
  cases List.mem_singleton.mp member
  exact prep.direct moves (source _ prep.body) safe

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
