module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsSliceCalls

@[expose] public section
/-! Read the submitted accumulator vector and transfer its length through both slice calls. -/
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

def finalRows (decl : Nat) (a : Addr) := a.field (.adt decl none) 3

def Counted (packet : Datum) (s : Surface) (k : Nat) :=
  ∀ (mem : Heap) ℓ, mem (.allocation ℓ) = packet →
    ∃ rows, (finalRows (tagFor s) (rotation s ℓ)).load mem = some (.vector rows) ∧
      rows.length = k

def VectorAt (decl k : Nat) (mem : Heap) :=
  ∃ a rows, mem (.localSlot 4) = .pointer a none ∧ Wiring.Outer a ∧
    (finalRows decl a).load mem = some (.vector rows) ∧ rows.length = k

theorem Main.counted (input : Main packet s mem) (shape : Counted packet s k)
    (ty : tagFor s = decl) : VectorAt decl k mem := by
  obtain ⟨ℓ,cell,ptr⟩ := input.proof
  obtain ⟨rows,read,len⟩ := shape mem ℓ cell
  subst decl
  exact ⟨_,rows,ptr,by cases s <;> intro d <;> exact nofun,read,len⟩

theorem final_rows {ty : Nat}
    (tr : Transition lib i j mem after) (slices : Slicing lib) (input : VectorAt ty k mem)
    (method : sliceFn i j = some 178) (pc : producer i j = some (d,178))
    (one : unary i j = true) (arg : carries i j 0 target = true)
    (safe : keeps [] i j = true) (apart : Parents.apart i j 5 2 4 target = true)
    (addr : ∀ (a : Addr) (m : Heap), m (.localSlot 4) = .pointer a none →
      readPart i j 5 2 target m = some (.pointer (finalRows ty a) none)) :
    ∃ a, after (.localSlot d) = .pointer (finalRows ty a) (some k) := by
  obtain ⟨a,rows,ptr,out,read,rfl⟩ := input
  refine ⟨a,?_⟩
  exact vec_received tr slices method (by decide) pc one arg
    (fun _ locals => locals.extract ptr apart (addr a)) safe
    (fun _ kept => (kept.load (a₀ := finalRows ty a) out).trans read)

theorem batch_views (path : Walk lib fused.id [369,373] mem after)
    (slices : Slicing lib) (input : VectorAt 45 k mem) :
    ∃ views, after (.localSlot 578) = .vector views ∧ views.length = k := by
  obtain ⟨mid,first,more⟩ := path.uncons
  obtain ⟨_,ptr⟩ := final_rows (d := 580) (target := 581) first slices input rfl rfl rfl rfl rfl rfl
    (by intro a m h; rw [←overwrite h];rfl)
  exact views_received (target := 579) (a := 11787) (b := 11274) (c := 533) (e := 11786)
    more.single slices rfl rfl rfl rfl ptr rfl rfl rfl

theorem nand_views (path : Walk lib prefixed.id [519,524] mem after)
    (slices : Slicing lib) (input : VectorAt 46 k mem) :
    ∃ views, after (.localSlot 730) = .vector views ∧ views.length = k := by
  obtain ⟨mid,first,more⟩ := path.uncons
  obtain ⟨_,ptr⟩ := final_rows (d := 732) (target := 733) first slices input rfl rfl rfl rfl rfl rfl
    (by intro a m h; rw [←overwrite h];rfl)
  exact views_received (target := 731) (a := 24402) (b := 11274) (c := 533) (e := 24401)
    more.single slices rfl rfl rfl rfl ptr rfl rfl rfl

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
