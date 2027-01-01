module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopCallbacks

@[expose] public section
/-! Check both the Boolean result and the final iterator using the real Rust callback blocks. -/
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

namespace Callbacks
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEval (vectorLen)

/-- Number of rows consumed, including the first mismatch. No callback
is made for the suffix after the first true reply. -/
abbrev Check := List Datum → Option Datum

def walk (check : Check) : List (List Datum) → Option (Bool × Nat)
  | [] => some (false,0)
  | x :: xs => do
    match ← check x with
    | .bits 1 => some (true,1)
    | .bits 0 => (walk check xs).map fun r => (r.1,r.2+1)
    | _ => none

variable {w : Nat} {rows : List (List Datum)} {f : Check}

def representable (rows : List (List Datum)) :=
  ∀ row ∈ rows, row.length < 2^64

theorem unequal_eq (lo : n < 2^64) (hi : w < 2^64) :
    unequal n w = (n != w).toNat := by
  by_cases h : n = w
  · subst n
    simp only [unequal,bne_self_eq_false]
    rfl
  have different : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 w := by
    intro eq
    apply h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
      using congrArg BitVec.toNat eq
  rw [unequal,bne_iff_ne.mpr different,bne_iff_ne.mpr h]
  rfl

theorem walk_eq (check : ∀ row, f row = some (.bits (unequal row.length w)))
    (lengths : representable rows) (bound : w < 2^64) :
    let widths := rows.map List.length
    let bad := fun n => n != w
    walk f rows = some (widths.any bad,min rows.length (widths.findIdx bad + 1)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have prev := ih (fun row k => lengths _ (List.mem_cons_of_mem r k))
    dsimp only at prev ⊢
    simp only [walk,check,unequal_eq (lengths _ List.mem_cons_self) bound,
      Option.bind_eq_bind,Option.bind_some,List.map_cons,List.any_cons,
      List.length_cons,List.findIdx_cons]
    cases mismatch : r.length != w
    · simp only [Bool.false_eq_true,ite_false,Bool.false_or,Bool.toNat_false,prev,
        Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
      omega
    simp only [Bool.toNat_true,ite_true,Bool.true_or,Option.some.injEq,Prod.mk.injEq,
      true_and]
    omega

def scan (a : Addr) (rows : List (List Datum)) (f : Check) : Option Reply :=
  (walk f rows).map fun r =>
    ⟨.bits r.1.toNat,[.update (.arg 0) (StdLib.iterator a rows.length r.2)]⟩

theorem scan_eq (check : ∀ row, f row = some (.bits (unequal row.length w)))
    (lengths : representable rows) (bound : w < 2^64) (a : Addr) :
    scan a rows f = some (StdLib.checkedRows a rows.length w (rows.map List.length)) := by
  rw [scan,walk_eq check lengths bound]
  rfl

theorem scan_co (lengths : representable rows) (a : Addr) (cleanup : Dispose) :
    scan a rows (callback Raw.coMismatch cleanup 388 (.bits 8)) =
      some (StdLib.checkedRows a rows.length 17 (rows.map List.length)) :=
  scan_eq (fun row => co row cleanup) lengths (by decide) a

theorem scan_acc (lengths : representable rows) (a : Addr) (rest : List Datum)
    (cleanup : Dispose) :
    scan a rows (callback Raw.accMismatch cleanup 389 (.data 47 none (.bits 1024 :: rest))) =
      some (StdLib.checkedRows a rows.length 2048 (rows.map List.length)) :=
  scan_eq (fun row => acc row rest cleanup) lengths (by decide) a

theorem scan_borrows (lengths : representable rows) (a : Addr) (bound : w < 2^64)
    (cleanup : Dispose) :
    scan a rows (callback Raw.borrowMismatch cleanup 390 (.bits w)) =
      some (StdLib.checkedRows a rows.length w (rows.map List.length)) :=
  scan_eq (fun row => borrows row w cleanup) lengths bound a

theorem scan_digits (lengths : representable rows) (a : Addr) (bound : w < 2^64)
    (cleanup : Dispose) :
    scan a rows (callback Raw.digitMismatch cleanup 642 (.bits w)) =
      some (StdLib.checkedRows a rows.length w (rows.map List.length)) :=
  scan_eq (fun row => digits row w cleanup) lengths bound a

end Callbacks

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
