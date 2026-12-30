module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOrdinary

@[expose] public section
/-!
# Identify successful public calls without filtering intermediate returns
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPublicCall

open HayateRustAccepted (Surface)
open HayateRustPrepared (prepared demo)
open HayateRustSource (sourceBody)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcFrame (enter Image)
open HayateRustUllbcDriver (Handler run)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcPassive (passive)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDispatch (Check Answer service cleanup unitResult verify forward)
open HayateRustUllbcMethod (cost)
open HayateRustUllbcPublic (Input)
open HayateRustCalls (Call)
open HayateRustUllbcOrdinary (execute classify accepted returned)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S α : Type} {surface : Surface} {seed : Image} {x : Input}
    {a : Call α} {h : Handler S} {i fuel gas : Nat} {lib : Service}
    {next : Check} {demoCall : Bool} {s t : S} {dis : Dispose}
    {v : Datum} {mem out : Heap}
/-- Preserve a returned Rust error when the wrapper calls the
    prepared method. A missing result still stops the caller. -/
def delegate (next : Check) (surface : Surface) (gas : Nat) (a : Call α)
    (seed : Image) : Check := fun decl args =>
  if decl = (sourceBody (prepared surface)).decl then
    match args with
    | [obj,stmt,proof] => classify (execute next surface false gas a
        (HayateRustUllbcEntry.relocate seed obj stmt proof))
    | _ => .failed
  else .failed
def runPublic (next : Check) (surface : Surface) (demoCall : Bool) (fuel gas : Nat)
    (a : Call α) (x : Input) : Option Datum :=
  if demoCall then
    execute (delegate next surface gas a (x.image surface)) surface true fuel a (x.image surface)
  else execute next surface false gas a (x.image surface)

theorem prepared_result :
    execute next surface false gas a (x.image surface) = some unitResult ↔
      cost surface ≤ gas ∧ x.valid surface = true ∧ verify next surface x = .accepted := by
  simp only [returned,HayateRustUllbcMethod.served,and_true]

theorem wrapper_result :
    execute next surface true fuel a (x.image surface) = some unitResult ↔
      2 ≤ fuel ∧ forward next surface x = .accepted := by
  simp only [returned,HayateRustUllbcMethod.wrapped,and_true]

theorem forwarded :
    forward (delegate next surface gas a (x.image surface)) surface x =
      classify (execute next surface false gas a (x.image surface)) := by
  simp only [forward,delegate,Input.publicArgs,HayateRustUllbcEntry.transferred]
  rfl

theorem accepted_iff :
    runPublic next surface demoCall fuel gas a x = some unitResult ↔
      (demoCall = true → 2 ≤ fuel) ∧ cost surface ≤ gas ∧
        x.valid surface = true ∧ verify next surface x = .accepted := by
  cases demoCall with
  | false => simp only [runPublic,Bool.false_eq_true,↓reduceIte,prepared_result,
      false_implies,true_and]
  | true => simp only [runPublic,ite_true,wrapper_result,forwarded,accepted,
      prepared_result,true_implies]
theorem same_success :
    runPublic next surface demoCall fuel gas a x = some unitResult ↔
    HayateRustUllbcEntry.runPublic next surface demoCall fuel gas a x = some unitResult := by
  simp only [accepted_iff,HayateRustUllbcEntry.returned,and_true]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPublicCall
