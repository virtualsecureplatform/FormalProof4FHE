module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsToSwitch

@[expose] public section
/-! Recover every reachable role input from the public verifier memory. -/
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
variable {rows views : List Datum} {decl : Nat}

open HayateRustVerifiers (role)

/-- Local properties of imports and destructor glue. None of the four
clauses quantifies over the verifier execution or successful submissions. -/
structure Host (lib : Imports S) : Prop where
  foreign : Foreign lib
  drops : LocalDrops lib.cleanup
  boxes : Boxes lib
  slices : Slicing lib

structure PacketData (s : Surface) (packet : Datum) (k : Nat) : Prop where
  fixed : value push packet = packet
  live : packet ≠ .vacant
  rows : Counted packet s k

structure Provenance (s : Surface) (packet : Datum) (k i : Nat) (mem : Heap) : Prop where
  parents : Front s packet k i mem
  handoff : i = 18 → Switched packet s k mem
  inner : i = 20 → Switched packet s k mem

theorem Provenance.next {callee : Nat}
    (prev : Provenance s packet k i mem) (edge : allowed i j callee = true)
    (call : Nested lib i j callee mem after) (host : Host lib)
    (data : PacketData s packet k) : Provenance s packet k callee after := by
  refine ⟨prev.parents.next edge call host.foreign data.fixed,?_,?_⟩
  · rintro rfl
    simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
    rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨variant,input,_⟩ := prev.parents.fused rfl
      obtain ⟨_,_,start,walk,send⟩ := call.batchTail host.foreign host.drops input data.live
      exact batch_key walk send host.foreign host.slices start variant data.fixed data.rows
    obtain ⟨variant,input⟩ := prev.parents.prefixed rfl
    obtain ⟨_,_,start,walk,send⟩ := call.nandTail host.foreign host.drops host.boxes input data.live
    exact nand_key walk send host.foreign host.slices start variant data.fixed data.rows
  rintro rfl
  simp only [allowed,Bool.and_eq_true,beq_iff_eq] at edge
  obtain ⟨rfl,rfl⟩ := edge
  exact (prev.handoff rfl).handoffs call data.fixed

theorem provenance (start : Seed entry.api entry.gates entry.heap packet k)
    (host : Host lib) (data : PacketData entry.api packet k)
    (reached : Reach lib pick entry i x mem xs ans y a) :
    Provenance entry.api packet k i (enter i mem xs) := by
  have first : Provenance entry.api packet k entry.api.id
      (Port.entered entry.api entry.gates entry.heap) := by
    refine ⟨start.front,?_,?_⟩ <;> intro bad
    all_goals cases h : entry.api <;> rw [h] at bad <;> contradiction
  exact (invariant (P := Provenance entry.api packet k) first
    (fun _ _ _ _ _ _ edge call prev => prev.next edge call host data) reached).2

/-- Every reachable batched verifier receives its own original proof
reference, setup projection and, where required, the registered slice
length. This applies before inspecting any later verifier slot. -/
theorem arguments_of_reach {left : Bool}
    (start : Seed entry.api entry.gates entry.heap packet k)
    (host : Host lib) (data : PacketData entry.api packet k)
    (reached : Reach lib pick entry (role left entry.api.kind) x mem xs ans y a) :
    Prelude.Arguments (Named entry.api packet left) k (role left entry.api.kind)
      (enter (role left entry.api.kind) mem xs) := by
  have seen := provenance start host data reached
  refine ⟨?_,?_,?_⟩
  · intro batch
    obtain ⟨_,input,bounds⟩ := seen.parents.fused batch
    have yes : left = true := by
      cases left
      · cases h : entry.api.kind <;> rw [h] at batch <;> contradiction
      rfl
    subst left
    exact ⟨input.arguments,bounds⟩
  · intro prefixed
    have yes : left = true := by
      cases left
      · cases h : entry.api.kind <;> rw [h] at prefixed <;> contradiction
      rfl
    subst left
    exact (seen.parents.prefixed prefixed).2.arguments
  intro key
  have no : left = false := by
    cases left
    · rfl
    cases h : entry.api.kind <;> rw [h] at key <;> contradiction
  subst left
  exact seen.inner key

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
