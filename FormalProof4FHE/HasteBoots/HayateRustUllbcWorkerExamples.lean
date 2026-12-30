module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerEvent

@[expose] public section
/-!
# Check callback order, captured data, empty ranges and short-circuit returns
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerExamples

open HayateRustSource (workerRange workerResult)
open HayateRustUllbcCall (Reply)
open HayateRustUllbcHeap (Address Heap Datum)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcParallel
open HayateRustUllbcStack (Child)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


private def captures := Datum.data 1222 none [.bits 8]
private def base := Address.root (.localSlot 3)
private def mem : Heap
  | .localSlot 3 => .vector [.bits 3,.bits 5]
  | _ => .vacant

private def task : Plan := ⟨2,captures,.range 0 3⟩

private def failure : Reply := ⟨.data workerResult (some 1) [.bits 17],[]⟩

private def item (fail : Option Nat) : Child (List Nat) := fun k seen h vs => do
  let [.pointer a none,.tuple [.bits n]] := vs | none
  let .data 1222 none [.bits 8] ← a.load h | none
  if k = 163 then
    return (if fail = some n then failure else accepted,seen ++ [n])
  else none
example : run (item none) 163 mem task [2,0,1] [] =
    some (accepted,[2,0,1]) := by rfl
example : run (item (some 0)) 163 mem task [2,0,1] [] =
    some (failure,[2,0]) := by rfl
example : run (item (some 0)) 163 mem task [] [] = some (accepted,[]) := by rfl
example : run (fun _ (_ : Nat) _ _ => none) 163 mem task [0] 7 = none := by rfl
example : check ⟨.data workerResult (some 0) [.bits 0],[]⟩ = none := by rfl
example : check ⟨.data workerResult (some 1) [.vacant],[]⟩ = none := by rfl
example : check ⟨accepted.value,[.update (.arg 1) (.bits 8)]⟩ = none := by rfl

private def vector : Plan := ⟨2,captures,.vector base [.bits 3,.bits 5]⟩

example : vector.values 1 =
    [.pointer (.root (.localSlot 2)) none,
     .tuple [.tuple [.bits 1, .pointer (.element base 1) none]]] := by rfl

example : Address.load (vector.heap mem) (.element base 1) = some (.bits 5) := by rfl
example : producer .borrow mem [.pointer base none] = some ⟨.pointer base none,[]⟩ := by rfl
example : producer .enumerate mem [.bits 5] = none := by rfl
example : sequence mem false (.data workerRange none [.bits 1,.bits 4]) =
    some (.range 1 4) := by rfl
example : Source.length (.range 5 2) = 0 := by rfl
example : Source.item (.range 17 21) 1 = .bits 18 := by rfl
example : select task [2,0,1] = [2,0,1] := by
  apply ite_eq_left
  exact .trans (.swap 0 2 [1]) (.cons _ (.swap 1 2 []))
example : select task [1,1,0] = [0,1,2] := by
  apply ite_eq_right
  intro h
  have invalid := h.symm.nodup_iff.mp List.nodup_range
  simp at invalid
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerExamples
