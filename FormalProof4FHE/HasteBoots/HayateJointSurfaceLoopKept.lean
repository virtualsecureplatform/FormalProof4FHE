module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopFootprint

@[expose] public section
/-! Check the complete noninterference certificate of a normal Rust block. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

def direct : Target → Bool
  | .direct .. => true
  | _ => false

def finish (keep : List Nat) (i j : Nat) : End → Bool
  | .jump _ => true
  | .call inv .. =>
    direct inv.func && (inv.args.all (allowed keep)) && writable keep inv.dest &&
    clearOf keep i j && safeCall i j inv.func
  | .bool (.move (.slot d _)) .. | .switchInt (.move (.slot d _)) .. =>
    !(keep.contains d)
  | _ => false

def checked (keep : List Nat) (i j : Nat) (b : BasicBlock) : Bool :=
  b.body.all (operation keep) && finish keep i j b.exit

def safeAt (keep : List Nat) (i j : Nat) :=
  (source i j).any (checked keep i j)

theorem prepared_kept (ok : prepare mem inv = some (req,after))
    (plain : direct inv.func = true) (safe : inv.args.all (allowed keep) = true) :
    Kept keep mem after := by
  obtain ⟨_,_,current,resolveAt,got⟩ := HayateRustUllbcCall.prepared ok
  cases e : inv.func <;> rw [e] at plain resolveAt <;> try contradiction
  rw [resolve] at resolveAt
  rw [(Prod.mk.inj (Option.some.inj resolveAt)).2]
  exact args_kept got safe

theorem call_kept (safe : Protected lib)
    (check : finish keep i j (.call inv k u) = true)
    (ok : InvocationAt (handler lib fuel depth) i j x mem inv req current ans updated after y) :
    Kept keep mem after := by
  simp only [finish,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨plain,moved⟩,localOnly⟩,free⟩,call⟩ := check
  exact ((prepared_kept ok.prepared plain moved).trans
    (effects_kept free (writes_safe safe call ok) ok.changed)).trans
      (write_kept ok.placed localOnly)

theorem local_leave (silent : quiet exit = true) (check : finish keep i j exit = true)
    (ok : leave cleanup false mem exit = some (pc,after)) : Kept keep mem after := by
  unfold finish at check
  split at check
  · cases ok
    exact unchanged ..
  · contradiction
  · rename_i d _ _ _
    have eq := (leave_slot ok (d := d) rfl).2
    rw [eq]
    exact (unchanged ..).write _ (by simpa using check)
  · rename_i d _ _ _
    have eq := (leave_slot ok (d := d) rfl).2
    rw [eq]
    exact (unchanged ..).write _ (by simpa using check)
  contradiction

theorem finish_kept (safe : Protected lib) (check : finish keep i j exit = true)
    (obs : Observed (handler lib fuel depth) i j x mem exit current y event)
    (ok : leave lib.cleanup false current exit = some (pc,after)) :
    Kept keep mem after := by
  cases obs with
  | localOnly _ no => exact local_leave no check ok
  | invoked _ _ _ seen =>
    cases ok
    exact call_kept safe check seen

theorem block_kept (safe : Protected lib) (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (check : safeAt keep i p.number = true) : Kept keep p.mem p.after := by
  simp only [safeAt,valid.hit,Option.any_some,checked,Bool.and_eq_true] at check
  exact (locals_kept valid.localRun check.1).trans (finish_kept safe check.2 valid.called valid.leaves)

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
