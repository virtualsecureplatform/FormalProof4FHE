module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPublicCall

@[expose] public section
/-!
# Kernel tests for public forwarding, budgets and Rust errors
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReturnExamples

open HayateRustUllbcHeap (Datum)
open HayateRustCalls (Call)
open HayateRustUllbcPublic (Input)
open HayateRustUllbcDispatch (Check unitResult)
open HayateRustUllbcPublicCall (runPublic)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


private def sample (n : Nat) : Input :=
  ⟨[],[],.array [],[],List.replicate n (.data 6 none []),
    [],List.replicate n (.tuple []),[],[],[],fun _ => .vacant,fun _ => .vacant⟩

private def args : Call Unit := ⟨fun _ => .fields [],.fields [],()⟩
private def rejected (x : Option Datum) : Bool :=
  match x with
  | some (.data 10 (some 1) [.data 11 none [_]]) => true
  | _ => false

private def yes : Check := fun _ _ => .accepted
private def absent : Check := fun _ _ => .failed

/-- With a forwarding stub, a short budget or an unavailable call
    has no result. The boundary checks below return an actual Err. -/
example : runPublic yes .direct16 false 0 1 args (sample 1) = none := by rfl
example : runPublic yes .direct16 true 1 2 args (sample 1) = none := by rfl
example : runPublic yes .batch16 false 0 4 args (sample 2) = none := by rfl
example : runPublic absent .wired17 true 2 5 args (sample 1) = none := by rfl

example : runPublic yes .direct16 true 2 2 args (sample 1) = some unitResult := by rfl
example : runPublic yes .batch16 false 0 5 args (sample 2) = some unitResult := by rfl
example : runPublic yes .nand17 true 2 5 args (sample 1) = some unitResult := by rfl
example : runPublic yes .wired17 false 0 5 args (sample 1024) = some unitResult := by rfl

example : rejected (runPublic absent .batch16 false 0 5 args (sample 1)) = true := by rfl
example : rejected (runPublic absent .batch16 true 2 5 args (sample 0)) = true := by rfl
example : rejected (runPublic absent .nand17 false 0 5 args (sample 0)) = true := by rfl
example : rejected (runPublic absent .wired17 true 2 5 args (sample 1025)) = true := by rfl
/-- Preserve the child error itself, including its payload. -/
example (e : Datum) :
    runPublic (fun _ _ => .rejected e) .batch16 true 2 5 args (sample 2) =
      some (.data 10 (some 1) [e]) := by rfl
private def counted : HayateRustUllbcDriver.Handler Nat :=
  fun _ _ n mem req => do
    let result ← HayateRustUllbcDispatch.service yes mem req
    return (result,n+1)

/-- The gate-count call and the verifier call update the same
    library state. The direct verifier only needs its one call. -/
example (n : Nat) :
    HayateRustUllbcOrdinary.invoke counted HayateRustUllbcDispatch.cleanup
      (HayateRustPrepared.prepared .batch16) 5 args ((sample 2).image .batch16) n =
      some (unitResult,n+2) := by rfl

example (n : Nat) :
    HayateRustUllbcOrdinary.invoke counted HayateRustUllbcDispatch.cleanup
      (HayateRustPrepared.prepared .direct16) 2 args ((sample 1).image .direct16) n =
      some (unitResult,n+1) := by rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReturnExamples
