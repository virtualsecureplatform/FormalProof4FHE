module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsBoxSites

@[expose] public section
/-! Resolve write-back paths on evaluated private-call arguments. -/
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

def intact (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => direct inv.func && inv.args.all (Scratch.allowed keep)
    | _ => false

structure Prepared (i j : Nat) (mem mid taken : Heap) (xs : List Datum) : Prop where
  body : Locals i j mem mid
  argument : ∀ n d, carries i j n d = true → xs[n]? = some (mid (.localSlot d))
  hold : ∀ keep, intact keep i j = true → Wiring.Kept keep mid taken

theorem prepared (hit : source i j = some raw)
    (code : raw.exit = .call inv d u) (steps : localSteps raw.body mem = some m₀)
    (run : prepare m₀ inv = some (req,m₁)) :
    Prepared i j mem m₀ m₁ req.values := by
  refine ⟨⟨raw,hit,steps⟩,?_,?_⟩
  · intro n r slot
    simp only [carries,hit,Option.any_some,code,Bool.and_eq_true] at slot
    obtain ⟨_,_,current,resolved,moved⟩ := HayateRustUllbcCall.prepared run
    have dir := slot.1
    cases eq : inv.func <;> rw [eq] at resolved dir <;> try contradiction
    have same := (Prod.mk.inj (Option.some.inj resolved)).2
    rw [←same] at moved
    exact moved_slot moved slot.2
  intro keep slots
  simp only [intact,hit,Option.any_some,code,Bool.and_eq_true] at slots
  exact prepared_kept run slots.1 slots.2

def scratchSlot (d : Nat) := d != 1 && d != 2 && d != 4

def contained (mem : Heap) (xs : List Datum) (p : Path) :=
  ∃ d, (follow mem xs p).bind Datum.target = some (.root (.localSlot d)) ∧
    scratchSlot d = true

theorem local_loans (changes : Updates mem xs post loans cs)
    (ok : ∀ p ∈ loans, contained mem xs p) :
    cs.all (localWrite scratchSlot mem xs) = true := by
  induction changes with
  | nil => rfl
  | @cons path c ps cs head _ ih =>
    obtain ⟨a,v,ref,_,rfl⟩ := head
    obtain ⟨d,loc,away⟩ := ok path List.mem_cons_self
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih (fun p h => ok p (List.mem_cons_of_mem _ h))⟩
    rw [localWrite,destination,loc]
    exact away

def mutableAt (i j : Nat) := do
  let raw ← source i j
  let .call inv .. := raw.exit | none
  let k ← route i j inv.func
  return paths k

def protectedDest (i j : Nat) :=
  (source i j).any fun b => match b.exit with
    | .call inv .. => writable [1,2,4] inv.dest
    | _ => false

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
