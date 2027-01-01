module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopTests

@[expose] public section
/-! Turn the prefix verifier's actual three short-circuit scans into per-gate facts using the mandatory outer lengths. -/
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

open HayateRustCalls (Value)

/-- The Boolean produced by a length-mismatch predicate over the entire
slice. The number of elements comes from the actual argument. -/
def mismatch (xs : Value α) (width : Nat) :=
  ((List.range xs.len).any fun j => (xs.get j).len != width).toNat

def uniform (xs : Value α) (width : Nat) :=
  ∀ j < xs.len, (xs.get j).len = width

theorem scanned {xs : Value α} (pass : mismatch xs n = 0) : uniform xs n := by
  simpa [uniform,mismatch,List.any_eq_false] using pass

def prefixInputs (a : Call α) : Readout := fun _ pc mem =>
  let data := a.arg 3
  let br := (data.get 5).get 0
  (pc = 92 → mem (.localSlot 95) = .bits (mismatch (data.get 2) 17)) ∧
  (pc = 97 → mem (.localSlot 103) = .bits (mismatch (data.get 3) 2048)) ∧
  (pc = 104 → mem (.localSlot 118) = .bits (mismatch br (br.get 0).len))

def prefixTask (a : Call α) : Demand where
  total := 1
  holds t _ :=
    let data := a.arg 3
    let br := (data.get 5).get 0
    match t with
    | 0 => uniform (data.get 2) 17
    | 1 => uniform (data.get 3) 2048
    | 2 => uniform br (br.get 0).len
    | _ => False

theorem prefix_eval (a : Call α) :
    CorrectAt S prefixScan prefixSlots prefixed.id (prefixInputs a) (prefixTask a) := by
  intro h cleanup p n dst valid info active zero
  obtain ⟨cols,words,carry⟩ := info
  simp only [prefixScan] at active zero ⊢
  revert zero active
  split
  · rename_i eq
    intro _ zero
    exact scanned ((actual valid eq.1 (prefix_cols (cols eq.1))).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    exact scanned ((actual valid eq.1 (prefix_rows (words eq.1))).symm.trans zero)
  split
  · rename_i eq
    intro _ zero
    exact scanned ((actual valid eq.1 (prefix_borrows (carry eq.1))).symm.trans zero)
  exact fun h _ => (h rfl).elim

theorem scanned_rows (ord : Ordered lib pick entry prefixed.id a x y)
    (info : Inspected lib pick entry prefixed.id a x y prefixScan (prefixInputs a))
    (counts : Outer a) : Fused (a.arg 3) true (a.arg 2).len := by
  have all := to_end prefix_goal prefix_ok (reqs := prefixTask a) (fun _ => le_rfl)
    ord (fun _ _ _ _ _ _ _ v => local_of_reports prefix_pins (prefix_eval a)
      v.2.2.2 v.2.1.top (info _ _ _ _ _ _ _ v))
  intro j hj
  exact ⟨all 0 Nat.zero_lt_one 0 (by decide) j (hj.trans_eq counts.1.symm),
    all 0 Nat.zero_lt_one 1 (by decide) j (hj.trans_eq counts.2.1.symm),
    all 0 Nat.zero_lt_one 2 (by decide) j (hj.trans_eq counts.2.2.symm)⟩

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
