module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLocalLibrary

@[expose] public section
/-!
# Count local, monitored and private invocation sites on the extracted Rust code
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallFamilies

open HayateRustSource (sourceBody siteHooks count ResultOp resultImplementation)
open HayateRustUllbc (BasicBlock Invocation Target End)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcDriver (Handler Receipt Matches invoke answer Next block)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcStack (Child Imports handler children)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcResult (Payload imports eval)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcReceipt (Account)
open HayateRustMir (SiteRef)
open HayateRustUllbcLocalReceipt (entered)
open HayateRustUllbcLocalLibrary
open HayateRustUllbcCallSites (body)
open HayateRustUllbcResultSites (fn)
open HayateRustUllbcInput (call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {ev : Option Receipt} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ph : Payload}
    {h : Handler S} {step : Next S} {r : Receipt} {e : End} {ref : SiteRef}
inductive Family
  | privateCall
  | observed
  | result
  | scalar
  | helper
  | unsupported
  deriving DecidableEq
/-- Per invocation partition. Built-in scalar operations do not make
    requests. Result operations are handled by the core evaluator. -/
def kind (i : Nat) (bb : BasicBlock) : Option Family :=
  match bb.exit with
  | .call inv .. =>
    match primary (siteHooks i bb.number) with
    | some ref => if (body i ref).isSome then some .privateCall else some .observed
    | none =>
      match fn inv.func with
      | some _ => some .result
      | none =>
        match call inv with
        | some (.external _) => some .helper
        | some _ => some .scalar
        | none => some .unsupported
  | _ => none

def all :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap (kind i)

def total (f : Family) := (all.filter (· == f)).length
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem partition :
    all.length = 4793 ∧ total .privateCall = 407 ∧ total .observed = 546 ∧
    total .result = 987 ∧ total .scalar = 385 ∧ total .helper = 2468 ∧
    total .unsupported = 0 := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallFamilies
