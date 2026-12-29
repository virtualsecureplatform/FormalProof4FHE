module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLoaded

@[expose] public section
/-!
# Prepared verifier rejection, downstream operands and unit return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDelegation

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open HayateRustUllbcExecute (run)
open HayateRustUllbcDispatch
open HayateRustUllbcResume (fixed query advance resume)
open HayateRustUllbcFrame (layout)
open HayateRustUllbcReborrow
open HayateRustUllbcReborrow (complete)
open HayateRustUllbcForward
open HayateRustUllbcGate (selected branch)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
variable {b : Bool}
theorem reborrowBatch :
    Reborrow (prepared .batch16) 5 10 13 3763 x.rows.length (start .batch16 false a x) := by
  constructor <;> rfl

theorem reborrowPrefix :
    Reborrow (prepared .nand17) 5 10 13 3763 x.rows.length (start .nand17 false a x) := by
  constructor <;> rfl

theorem target (many : s ≠ .direct16) :
    query (service next) (prepared s) 5 (start s false a x) = sent (verify next s x) := by
  cases s with
  | direct16 => contradiction
  | wired17 => rfl
  | batch16 =>
    rw [(reborrowBatch (a := a) (x := x)).observed]
    let m := held (ready (prepared .batch16) 5 10 13 x.rows.length (start .batch16 false a x))
      (block (prepared .batch16) 5).exit
    rw [HayateRustUllbcLoaded.invoked (decl := (sourceBody (Surface.batch16).id).decl)
      (args := [pointer 1,verifierRef,pointer 2 (some x.rows.length),pointer 3])
      (after := m) (by rfl) (by decide +kernel) (by decide +kernel)]
    exact four next (sourceBody (Surface.batch16).id).decl (mem := m) (x := x)
      (first := .data 0 none x.bundle) (second := .data 4 none x.verifier)
      (fourth := .data (proofType .batch16) none x.proof) rfl rfl rfl rfl
  | nand17 =>
    rw [(reborrowPrefix (a := a) (x := x)).observed]
    let m := held (ready (prepared .nand17) 5 10 13 x.rows.length (start .nand17 false a x))
      (block (prepared .nand17) 5).exit
    rw [HayateRustUllbcLoaded.invoked (decl := (sourceBody (Surface.nand17).id).decl)
      (args := [pointer 1,verifierRef,pointer 2 (some x.rows.length),pointer 3])
      (after := m) (by rfl) (by decide +kernel) (by decide +kernel)]
    exact four next (sourceBody (Surface.nand17).id).decl (mem := m) (x := x)
      (first := .data 0 none x.bundle) (second := .data 4 none x.verifier)
      (fourth := .data (proofType .nand17) none x.proof) rfl rfl rfl rfl
def lastTwo (next : Check) (s : Surface) (a : Call α) (x : Input) (r : Answer) :=
  ((advance (fixed (sent r)) cleanup (prepared s) 5 (start s false a x)).bind
    (fun out => run (service next) cleanup (prepared s) 1 out.1 out.2)).bind
      (fun out => (out (.localSlot 0)).present)

theorem last_result (many : s ≠ .direct16) :
    lastTwo next s a x reply = reply.normal := by
  unfold lastTwo
  cases s with
  | direct16 => contradiction
  | wired17 => cases reply <;> rfl
  | batch16 =>
    rw [(reborrowBatch (a := a) (x := x)).advanced]
    cases reply <;> rfl
  | nand17 =>
    rw [(reborrowPrefix (a := a) (x := x)).advanced]
    cases reply <;> rfl

theorem refused (many : s ≠ .direct16) :
    (run (service next) cleanup (prepared s) 2 (some 6) (start s false a x)).bind
        (fun out => (out (.localSlot 0)).present) = none := by
  cases s <;> first | contradiction | rfl
theorem five (many : s ≠ .direct16) :
    execute next s false 5 a x =
      if x.valid s then (verify next s x).normal else none := by
  rw [branch (fuel := 2) many,HayateRustUllbcGateState.clear many]
  cases h : x.valid s with
  | false => exact refused many
  | true =>
    change (run _ _ (prepared s) 2 (some 5) _).bind _ = _
    rw [resume (target many)]
    exact last_result many
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDelegation
