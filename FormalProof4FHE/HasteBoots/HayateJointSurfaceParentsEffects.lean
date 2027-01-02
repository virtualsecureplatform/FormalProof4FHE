module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsPaths

@[expose] public section
/-! Track the memory footprint of external operations in parent frames. -/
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

def localWrite (scope : Nat → Bool) (mem : Heap) (xs : List Datum) (c : Change) :=
  match (destination mem xs c).bind HayateRustUllbcEffects.base with
  | some (.localSlot d) => scope d
  | _ => false

theorem local_effect (ok : HayateRustUllbcEffects.apply mem xs m₀ c = some after)
    (check : localWrite scope mem xs c = true) (away : keep.all (fun d => !scope d) = true) :
    Wiring.Kept keep m₀ after := by
  obtain ⟨ptr,loc,wrote⟩ := changed ok
  simp only [localWrite,loc,Option.bind_some] at check
  split at check <;> try contradiction
  rename_i d found
  refine ⟨fun r => store_away wrote (.inl (by rw [found];simp)),
    fun r => store_away wrote (.inr ⟨r,rfl⟩),List.map_inj_left.mpr ?_⟩
  intro r active
  apply store_away wrote
  left
  intro eq
  cases found.symm.trans eq
  have h := List.all_eq_true.mp away _ active
  simp [check] at h

theorem local_effects (ok : cs.foldlM (HayateRustUllbcEffects.apply mem xs) m₀ = some after)
    (check : cs.all (localWrite scope mem xs) = true)
    (away : keep.all (fun d => !scope d) = true) : Wiring.Kept keep m₀ after := by
  induction cs generalizing m₀ with
  | nil => cases ok;exact unchanged ..
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    exact (local_effect first head away).trans (ih rest tail)

def monitored (i : Nat) := [0,1,2,3,4,6,7].contains i

/-- Parameter, setup, configuration, proof and gate references, the gate and
digit counts, widths, normalized statements, separated outputs and the result
of public_oracles are protected across calls. Assembled claim lists must
survive the subsequent root and layout computations. The sampled rows, shared proof
reference and returned queries must also survive until their consumers.
The public transcript receiver is slot 31. The pure operations that prepare
a private loan or a slice must leave all slots intact. -/
def writableAt (i j d : Nat) :=
  match i with
  | 0 | 1 | 4 => j == 44 && d == 31
  | 6 => !([196,340,343,369,373,377,381,385,389,393].contains j) && d != 1 && d != 2 &&
      d != 3 && d != 4 && d != 11 && d != 57 && d != 58 && d != 60 && d != 68 &&
      d != 142 && d != 171 && d != 182 && d != 188 && d != 292 && d != 322 &&
      d != 396 && d != 397 && d != 400
  | 7 => !([220,268,275,459,462,465,468,475,507,519,524,528,532,536,539,542].contains j) &&
      d != 1 && d != 2 && d != 3 && d != 4 && d != 11 &&
      d != 37 && d != 38 && d != 40 && d != 48 && d != 148 && d != 191 &&
      d != 202 && d != 208 && d != 312 && d != 342 && d != 556 && d != 557 && d != 560
  | _ => false

def allocating (i j : Nat) := i == 7 && (j == 454 || j == 498)

def AtExit (i j : Nat) (mid : Heap) (exit : End) :=
  ∃ raw mem, source i j = some raw ∧ localSteps raw.body mem = some mid ∧ raw.exit = exit

/-- Requests must come from the actual caller block. The initial heap
may be arbitrary, and no assumption about acceptance is required. -/
def Issued (i j : Nat) (taken : Heap) (req : Request) :=
  ∃ mid inv d u, AtExit i j mid (.call inv d u) ∧ prepare mid inv = some (req,taken)

def Foreign (lib : Imports S) :=
  ∀ i j x mem req ans y, monitored i = true → allocating i j = false →
    Issued i j mem req → lib.foreign i j x mem req = some (ans,y) →
    ans.changes.all (localWrite (writableAt i j) mem req.values) = true

def privatePure (i j : Nat) (fn : Target) :=
  match route i j fn with
  | some k => (paths k).isEmpty
  | none => true

def outside (keep : List Nat) (i j : Nat) :=
  monitored i && !allocating i j && keep.all (fun d => !writableAt i j d)

theorem foreign_effect (safe : Foreign lib) (check : privatePure i j inv.func = true)
    (away : outside keep i j = true) (issued : Issued i j current req)
    (call : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y) :
    Wiring.Kept keep current updated := by
  obtain ⟨pair,slots⟩ := Bool.and_eq_true_iff.mp away
  obtain ⟨supported,noBox⟩ := Bool.and_eq_true_iff.mp pair
  apply local_effects call.changed _ slots
  have target := resolved i j call.prepared
  have actual := call.called
  have same := (HayateRustUllbcCall.prepared call.prepared).1
  rw [handler,dispatch,target,same] at actual
  unfold privatePure at check
  cases loc : route i j inv.func with
  | some k =>
    rw [loc] at check actual
    have zero : paths k = [] := List.isEmpty_iff.mp check
    cases depth with
    | zero => contradiction
    | succ d =>
      obtain ⟨post,frame⟩ := child_iff.mp actual
      rw [no_changes frame.returned zero]
      rfl
  | none =>
    rw [loc] at actual
    cases result : Results.lookup inv.func with
    | none =>
      rw [result] at actual
      exact safe _ _ _ _ _ _ _ supported (by simpa using noBox) issued actual
    | some pair =>
      obtain ⟨id,op⟩ := pair
      rw [result] at actual
      obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp actual
      cases eq
      rfl

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
