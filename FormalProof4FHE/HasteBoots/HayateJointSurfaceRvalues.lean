module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePreserve

@[expose] public section
/-! Evaluate operands using the type numbers of the projected caller extraction and the three checked pointer conversions. Moving a value cannot create an observable tag. -/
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

def calculate (ty : Nat) (f : BinOp) (x y : Nat) : Option Nat :=
  if ty = releaseLayout.unsigned .usize ∨ ty = releaseLayout.unsigned .u64 then HayateRustUllbcRvalue.word f x y
  else if ty = releaseLayout.unsigned .u32 then
    let a := unsigned .u32 x
    let b := unsigned .u32 y
    match f with
    | .eq => some (a == b).toNat
    | .ne => some (a != b).toNat
    | _ => none
  else if ty = releaseLayout.unsigned .u128 then
    match f with
    | .wrapMul => some (unsigned .u128 (x * y))
    | .ge => some (decide (unsigned .u128 x ≥ unsigned .u128 y)).toNat
    | _ => none
  else none

def binary (mem : Heap) (f : BinOp) (x y : HayateRustUllbc.Operand) : Option (Datum × Heap) := do
  let (a,next) ← take mem x
  let (b,after) ← take next y
  let z ← calculate x.ty f (← a.bits?) (← b.bits?)
  return (.bits z,after)

def cast : Cast → Datum → Option Datum
  | .scalar src dst, .bits n => some (.bits (unsigned dst (unsigned src n)))
  | .boolNot, .bits b => if b ≤ 1 then some (.bits (1-b)) else none
  | .boolToU64, .bits b => if b ≤ 1 then some (.bits b) else none
  | .unsize _ _ len, .pointer addr none => some (.pointer addr (some len))
  | .transmute src dst, .pointer addr none =>
    if boxPointer src dst then some (.pointer addr none) else none
  | _,_ => none

def evaluate (mem : Heap) : HayateRustUllbc.Value → Option (Datum × Heap)
  | .use x _ => take mem x
  | .discriminant p => do return (.bits (← (← HayateRustUllbcHeap.read mem p).tag),mem)
  | .ref _ src md | .rawShared src md => borrow mem src md
  | .binary f x y => binary mem f x y
  | .cast c x => do
    let (a,after) ← take mem x
    return (← cast c a,after)
  | .aggregate form args => do
    let (xs,after) ← takeAll mem args
    return (← aggregate form xs,after)
  | .repeatValue x _ n => do
    let (a,after) ← take mem x
    return (.array (List.replicate n a),after)

/-- Every assignment in this extraction uses the same declaration on
both sides. The layout checker records no ad hoc type conversions. -/
theorem direct_copy (src dst : Nat) : equivalentDecls src dst = none := rfl

def step (mem : Heap) : HayateRustUllbc.Step → Option Heap
  | .live d | .dead d => some (replace mem (.localSlot d) .vacant)
  | .mention _ => some mem
  | .assign dst rhs => do
    let (v,after) ← evaluate mem rhs
    write after dst v

def localSteps : List HayateRustUllbc.Step → Heap → Option Heap
  | [], mem => some mem
  | st :: rest, mem => do localSteps rest (← step mem st)

theorem binary_preserves (ok : binary mem expr x₀ x₁ = some (v,after)) :
    Stable mem after := by
  rw [binary] at ok
  obtain ⟨⟨_,_⟩,left,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,right,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact (moved left).trans (moved right)

theorem borrowed {place : Place} (ok : borrow mem place arg = some (v,after)) :
    Stable mem after := by
  rw [borrow] at ok
  obtain ⟨addr,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨md,_⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  · cases ok; exact moved read
  split at ok
  · split at ok <;> first | contradiction | cases ok;exact moved read
  cases ok
  exact moved read

theorem evaluated (ok : evaluate mem rhs = some (v,after)) : Stable mem after := by
  cases rhs <;> rw [evaluate] at ok
  · exact moved ok
  · exact borrowed ok
  · exact borrowed ok
  · exact binary_preserves ok
  · obtain ⟨⟨_,_⟩,move,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact moved move
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .refl _
  · obtain ⟨⟨_,_⟩,all,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact movedAll all
  obtain ⟨⟨_,_⟩,move,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact moved move

theorem local_steps (ok : localSteps (st :: ss) mem = some post) :
    ∃ after, step mem st = some after ∧ localSteps ss after = some post := by
  rw [localSteps] at ok
  exact Option.bind_eq_some_iff.mp ok

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
