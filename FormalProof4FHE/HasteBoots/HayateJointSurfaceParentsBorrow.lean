module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsRetained

@[expose] public section
/-! Model the Rust accumulator-slice conversion and prove row identity and length. -/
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

/-- The projected verifier maps Vec::as_slice over the accumulator
vectors in order. Every returned slice names its original row. -/
def asSlices (a : Addr) (j : Nat) : List Datum → Option (List Datum)
  | [] => some []
  | .vector row :: rest => do
    let tail ← asSlices a (j+1) rest
    return .pointer (.element a j) (some row.length) :: tail
  | _ => none

theorem asSlices_length (ok : asSlices a₀ j rows = some views) : views.length = rows.length := by
  induction rows generalizing j views with
  | nil => cases ok;rfl
  | cons row rest ih =>
    cases row <;> try contradiction
    rw [asSlices] at ok
    obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact congrArg Nat.succ (ih run)

theorem asSlices_row (ok : asSlices a₀ j rows = some views) (pos : rows[n]? = some v) :
    ∃ row, v = .vector row ∧
      views[n]? = some (.pointer (.element a₀ (j+n)) (some row.length)) := by
  induction rows generalizing j views n with
  | nil => contradiction
  | cons row rest ih =>
    cases row <;> try contradiction
    rw [asSlices] at ok
    obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    cases n with
    | zero =>
      cases pos
      exact ⟨_,rfl,rfl⟩
    | succ n =>
      rw [List.getElem?_cons_succ] at pos ⊢
      rw [show j + (n+1) = j+1+n by omega]
      exact ih run pos

def accumulatorSlices (mem : Heap) : List Datum → Option Reply
  | [.pointer a (some n)] => do
    let .array rows ← (Addr.slice a n).load mem | none
    return ⟨.vector (← asSlices a 0 rows),[]⟩
  | _ => none

def sliceMethod (decl : Nat) (mem : Heap) (xs : List Datum) :=
  if decl = 205 then accumulatorSlices mem xs else StdLib.sliceView mem xs

def sliceFn : Nat → Nat → Option Nat
  | 6,369 | 6,377 | 7,519 | 7,528 => some 178
  | 6,373 | 6,381 | 7,524 | 7,532 => some 205
  | 6,385 | 6,389 | 7,536 | 7,539 => some 208
  | 6,393 | 7,542 => some 73
  | _,_ => none

def Slicing (lib : Imports S) :=
  ∀ i j decl x mem req ans y, sliceFn i j = some decl → req.func = .direct decl →
    lib.foreign i j x mem req = some (ans,y) → sliceMethod decl mem req.values = some ans

theorem sliced_length (ok : accumulatorSlices mem [.pointer a₀ (some k)] = some ans) :
    ∃ views, ans = ⟨.vector views,[]⟩ ∧ views.length = k := by
  simp only [accumulatorSlices,Addr.load,Option.bind_eq_bind] at ok
  obtain ⟨_,load,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,load⟩ := Option.bind_eq_some_iff.mp load
  obtain ⟨all,_,load⟩ := Option.bind_eq_some_iff.mp load
  split at load <;> try contradiction
  rename_i bound
  cases load
  obtain ⟨result,got,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨_,rfl,(asSlices_length got).trans (by simp [List.length_take,Nat.min_eq_left bound])⟩

theorem slice_view (ok : StdLib.sliceView mem [.pointer a₀ none] = some ans)
    (read : a₀.load mem = some (.vector rows)) :
    ans = ⟨.pointer a₀ (some rows.length),[]⟩ := by
  rw [StdLib.sliceView,read] at ok
  exact (Option.some.inj ok).symm

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
