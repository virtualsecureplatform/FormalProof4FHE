module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsScanned

@[expose] public section
/-! Give transcript scripts a checked local write set without changing their returned values. -/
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

open Erasure (Base Annotation instrument)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
variable {radix : Radix} {other : Other}
open Logged (Script)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {state : T} {cur endCur : Cursor} {tokens : List Token} {chunks : List Bytes}
    {tagged : Erasure.Note α}

/-- A method with a local write set can still issue adaptive transcript
requests. Each successful leaf carries the writes for this exact call. -/
structure Delivery (T : Type) (i j : Nat) (mem : Heap) (req : Request) where
  result : Reply
  state : T
  valid : validWrites i j mem req result

def Delivery.pure (v : Datum) (state : T) : Delivery T i j mem req :=
  ⟨⟨v,[]⟩,state,rfl⟩

def Delivery.update (v : Datum) (state : T) (c : Change)
    (ok : localWrite (writableAt i j) mem req.values c = true) : Delivery T i j mem req :=
  ⟨⟨v,[c]⟩,state,Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩⟩

def Delivery.erase : Script (Delivery T i j mem req) → Script (Reply × T)
  | .done d => .done (d.result,d.state)
  | .step op next => .step op fun reply => erase (next reply)

theorem Delivery.writes (code : Script (Delivery T i j mem req))
    (run : Script.Returns w cur (Delivery.erase code) (ans,state) endCur tokens chunks) :
    validWrites i j mem req ans := by
  induction code generalizing cur endCur tokens chunks with
  | done d =>
    rw [Delivery.erase] at run
    cases run
    exact d.valid
  | step op next ih =>
    rw [Delivery.erase] at run
    cases run with
    | step _ _ _ _ rest => exact ih _ rest

abbrev ParentMethods (T : Type) :=
  ∀ (i j : Nat), Base T → (mem : Heap) → (req : Request) →
    Option (Script (Delivery T i j mem req))

def localMethod (methods : ParentMethods T) (i j : Nat) (start : Base T)
    (mem : Heap) (req : Request) : Logged.Method α T :=
  match methods i j start mem req with
  | some code => .script (Delivery.erase code)
  | none => .reject

theorem local_writes {methods : ParentMethods T}
    (call : (localMethod methods i j start mem req).Responds obj setup w start ans stop tagged) :
    validWrites i j mem req ans := by
  unfold localMethod at call
  split at call
  · rename_i code _
    cases call with
    | script run => exact Delivery.writes code run
  cases call

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
