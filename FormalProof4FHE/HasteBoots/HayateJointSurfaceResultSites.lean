module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceResults

@[expose] public section
/-! Validate all 704 standard Rust Result operations, including the moved receiver and the distinction from monitored verifier calls. -/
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

namespace Results

def name : ResultOp → String
  | .branch .. => "core::result::impl::branch"
  | .residual .. => "core::result::impl::from_residual"
  | .mapErr .. => "core::result::impl::map_err"
  | .map .. => "core::result::impl::map"
  | .expect _ => "core::result::impl::expect"

def lookup : Target → Option (Nat × ResultOp)
  | .direct id _ => (resultImplementation id).map fun op => (id,op)
  | _ => none

def ordinary : Callee → Bool
  | .other => true
  | _ => false

def linkedCall (i j : Nat) (inv : Invocation) :=
  match lookup inv.func with
  | none => ordinary (regular inv)
  | some (id,op) =>
    inv.func.path == name op && (index id).isNone &&
    (reference (siteHooks i j)).isNone && releaseLayout.resultDecl (receiver op) &&
    (inv.args.head?.bind HayateRustUllbc.Operand.direct).isSome

def verified (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. => linkedCall i raw.number inv
  | _ => true

set_option maxHeartbeats 280000000 in
set_option maxRecDepth 100000 in
theorem check :
    (List.range count).all (fun i => (sourceBody i).blocks.all (verified i)) = true ∧
    tableSize (fun _ _ inv => (lookup inv.func).isSome) = 704 := by
  decide +kernel

theorem consistent (top : i < count) (hit : source i j = some raw)
    (last : raw.exit = .call inv k u) : linkedCall i j inv = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check.1 i (List.mem_range.mpr top)) raw
    (List.mem_of_find?_eq_some hit)
  rwa [verified,last,number hit] at h

theorem unhandled (link : linkedCall i j inv = true)
    (noneAt : lookup inv.func = none) : regular inv = .other := by
  rw [linkedCall,noneAt] at link
  cases e : regular inv <;> rw [e] at link <;> contradiction

theorem recognized (link : linkedCall i j inv = true) (atOp : lookup inv.func = some (id,op)) :
    inv.func = .direct id (name op) ∧ index id = none ∧
    reference (siteHooks i j) = none ∧
    releaseLayout.resultDecl (receiver op) = true ∧
    ∃ src, inv.args.head?.bind HayateRustUllbc.Operand.direct = some src ∧
      regular inv = kind op src := by
  simp only [linkedCall,atOp,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at link
  obtain ⟨⟨⟨⟨path,absent⟩,quiet⟩,decl⟩,found⟩ := link
  obtain ⟨src,first⟩ := Option.isSome_iff_exists.mp found
  refine ⟨?_,absent,quiet,decl,src,first,?_⟩
  · cases e : inv.func <;> rw [e] at path atOp <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp atOp
    cases eq
    rw [←path]
    rfl
  · unfold regular
    rw [path,first]
    cases op <;> rfl

theorem monitored (link : linkedCall i j inv = true)
    (visible : reference (siteHooks i j) = some ref) : lookup inv.func = none := by
  cases e : lookup inv.func with
  | none => rfl
  | some x =>
    obtain ⟨id,op⟩ := x
    rw [(recognized link e).2.2.1] at visible
    contradiction

end Results

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
