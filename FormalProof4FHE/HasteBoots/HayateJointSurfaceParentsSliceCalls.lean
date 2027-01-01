module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsBorrow

@[expose] public section
/-! Trace the slice operations back to successful calls and their exact arguments. -/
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

def unary (i j : Nat) :=
  (source i j).any fun raw => match raw.exit with
    | .call inv .. => inv.args.length == 1
    | _ => false

theorem slice_received (tr : Transition lib i j mem after) (slices : Slicing lib)
    (method : sliceFn i j = some decl) (pc : producer i j = some (d,decl))
    (one : unary i j = true) (arg : carries i j 0 target = true)
    (input : ∀ m, Locals i j mem m → m (.localSlot target) = v)
    (safe : keeps keep i j = true) :
    ∃ taken answer, Wiring.Kept keep mem taken ∧ sliceMethod decl taken [v] = some answer ∧
      after (.localSlot d) = answer.value := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := tr
  obtain ⟨r,event,name,result,_,slot⟩ := produced pc ok rfl
  have seen := ok.called
  rw [event] at seen
  obtain ⟨⟨_,_,term⟩,call⟩ := seen.visible
  simp only [unary,keeps,ok.hit,Option.any_some,term,Bool.and_eq_true,beq_iff_eq] at one safe
  have prior := (Scratch.locals_kept ok.localRun safe.1).trans
    (prepared_kept call.prepared safe.2.1 safe.2.2)
  have prep := prepared ok.hit term ok.localRun call.prepared
  have hit := (prep.argument 0 target arg).trans (congrArg some (input _ prep.body))
  have size := (HayateRustUllbcCall.prepared call.prepared).2.1.trans one
  obtain ⟨value,eq⟩ := List.length_eq_one_iff.mp size
  rw [eq] at hit
  cases hit
  refine ⟨_,_,prior,?_,slot⟩
  rw [←eq]
  exact slices _ _ _ _ _ _ _ _ method name result

theorem vec_received (tr : Transition lib i j mem after) (slices : Slicing lib)
    (method : sliceFn i j = some decl) (which : decl ≠ 205)
    (pc : producer i j = some (d,decl)) (one : unary i j = true)
    (arg : carries i j 0 target = true)
    (input : ∀ m, Locals i j mem m → m (.localSlot target) = .pointer a₀ none)
    (safe : keeps keep i j = true)
    (read : ∀ m, Wiring.Kept keep mem m → a₀.load m = some (.vector rows)) :
    after (.localSlot d) = .pointer a₀ (some rows.length) := by
  obtain ⟨taken,answer,kept,reply,eq⟩ := slice_received tr slices method pc one arg input safe
  rw [sliceMethod,ite_eq_right which] at reply
  rw [eq,slice_view reply (read taken kept)]

theorem views_received {src a b c e : Nat} (tr : Transition lib i j mem after) (slices : Slicing lib)
    (method : sliceFn i j = some 205) (pc : producer i j = some (d,205))
    (one : unary i j = true) (arg : carries i j 0 target = true)
    (ptr : mem (.localSlot src) = .pointer a₀ (some k))
    (safe : apart i j 0 1 src target = true)
    (instruction : (source i j).map (fun b => (b.body.drop 0).take 1) =
      some [reborrow src target a b c e])
    (quiet : keeps [] i j = true) :
    ∃ views, after (.localSlot d) = .vector views ∧ views.length = k := by
  obtain ⟨_,answer,_,reply,eq⟩ := slice_received tr slices method pc one arg
    (fun _ locals => locals.slice ptr safe instruction) quiet
  obtain ⟨views,rfl,len⟩ := sliced_length (k := k) (a₀ := a₀) reply
  exact ⟨views,eq,len⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
