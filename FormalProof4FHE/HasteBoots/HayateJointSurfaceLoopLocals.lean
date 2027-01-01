module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPrefixProof

@[expose] public section
/-! Certify which Rust local operations can touch only temporary slots. -/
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

def writable (keep : List Nat) : Place → Bool
  | .slot d _ => !(keep.contains d)
  | .field parent .. => writable keep parent
  | _ => false

def allowed (keep : List Nat) : HayateRustUllbc.Operand → Bool
  | .move p => writable keep p
  | _ => true

def inputs (keep : List Nat) : HayateRustUllbc.Value → Bool
  | .use x _ | .cast _ x | .repeatValue x .. | .ref _ _ x | .rawShared _ x => allowed keep x
  | .discriminant _ => true
  | .binary _ x y => allowed keep x && allowed keep y
  | .aggregate _ xs => xs.all (allowed keep)

def operation (keep : List Nat) : HayateRustUllbc.Step → Bool
  | .live d | .dead d => !(keep.contains d)
  | .mention _ => true
  | .assign dst r => writable keep dst && inputs keep r

theorem unchanged (keep : List Nat) (mem : Heap) : Kept keep mem mem :=
  ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem write_kept {dest : Place} (ok : write mem dest v = some after)
    (localOnly : writable keep dest = true) : Kept keep mem after := by
  induction dest generalizing v with
  | slot d ty =>
    have same := Option.some.inj
      (show some (replace mem (.localSlot d) v) = some after from ok)
    rw [←same]
    exact (unchanged keep mem).write v (by simpa [writable] using localOnly)
  | field parent form k ty ih =>
    rw [write,address] at ok
    cases atParent : address mem parent with
    | none => rw [atParent] at ok;contradiction
    | some a =>
      simp only [atParent,Option.bind_eq_bind,Option.bind_some,pure,store] at ok
      obtain ⟨obj,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨fields,_,stored⟩ := Option.bind_eq_some_iff.mp rest
      split at stored <;> try contradiction
      apply ih (v := rebuild form (fields.set k v)) _ localOnly
      rw [write,atParent]
      exact stored
  | _ => contradiction

theorem take_kept (ok : take mem arg = some (v,after))
    (localOnly : allowed keep arg = true) : Kept keep mem after := by
  rw [take] at ok
  obtain ⟨val,_,run⟩ := Option.bind_eq_some_iff.mp ok
  cases arg with
  | move p =>
    obtain ⟨_,w,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq
    exact write_kept w localOnly
  | _ =>
    cases run
    exact unchanged ..

theorem args_kept (ok : takeAll mem args = some (xs,after))
    (localOnly : args.all (allowed keep) = true) : Kept keep mem after := by
  induction args generalizing mem xs with
  | nil => cases ok;exact unchanged ..
  | cons a args ih =>
    obtain ⟨v,next,rest,got,run,_⟩ := HayateRustUllbcMove.cons ok
    have all := Bool.and_eq_true_iff.mp localOnly
    exact (take_kept got all.1).trans (ih run all.2)

theorem borrow_kept {place : Place} (ok : borrow mem place arg = some (v,after))
    (localOnly : allowed keep arg = true) : Kept keep mem after := by
  rw [borrow] at ok
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,got,run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  repeat' first | contradiction | cases run; exact take_kept got localOnly | split at run

theorem binary_kept (ok : binary mem expr x₀ x₁ = some (v,after))
    (localOnly : (allowed keep x₀ && allowed keep x₁) = true) : Kept keep mem after := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp localOnly
  rw [binary] at ok
  obtain ⟨⟨_,_⟩,left,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,right,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact (take_kept left a).trans (take_kept right b)

theorem eval_kept (ok : MachineCode.evaluate mem rhs = some (v,after))
    (localOnly : inputs keep rhs = true) : Kept keep mem after := by
  cases rhs <;> rw [MachineCode.evaluate] at ok
  case use => exact take_kept ok localOnly
  case binary => exact binary_kept ok localOnly
  case ref => exact borrow_kept ok localOnly
  case rawShared => exact borrow_kept ok localOnly
  case discriminant =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact unchanged ..
  case aggregate =>
    obtain ⟨⟨_,_⟩,got,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact args_kept got localOnly
  case cast =>
    obtain ⟨⟨_,_⟩,got,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact take_kept got localOnly
  case repeatValue =>
    obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact take_kept got localOnly

theorem step_kept (ok : MachineCode.step mem st = some after)
    (localOnly : operation keep st = true) : Kept keep mem after := by
  cases st <;> rw [MachineCode.step] at ok
  case assign =>
    obtain ⟨⟨_,_⟩,got,w⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp localOnly
    exact (eval_kept got b).trans (write_kept w a)
  case mention => cases ok;exact unchanged ..
  all_goals
    cases ok
    exact (unchanged ..).write _ (by simpa [operation] using localOnly)

theorem locals_kept (ok : localSteps ss mem = some after)
    (localOnly : ss.all (operation keep) = true) : Kept keep mem after := by
  induction ss generalizing mem with
  | nil => cases ok;exact unchanged ..
  | cons st ss ih =>
    obtain ⟨_,got,rest⟩ := local_steps ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp localOnly
    exact (step_kept got a).trans (ih rest b)

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
