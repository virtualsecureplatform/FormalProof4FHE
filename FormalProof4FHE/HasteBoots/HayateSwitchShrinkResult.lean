module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkLists

@[expose] public section
/-! Decoding the observed receiver after fold gives the complete residual recurrence. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Expansion (extend)
variable {p q : Plan K}


def decode (q : Plan K) (v : V) (h : Heap) : Option (Residual Goldilocks q) := do
  let .data 1 cow := v.field 0 | none
  let .custom (.values k f) := cow 0 | none
  let .custom (.ext x) := v.field 1 | none
  if k = q.k then
    some ⟨fun i => f i,x,List.ofFn (fun i : Fin h.terms => readTerm q.m (h.tensor i)),
      List.ofFn (fun i : Fin h.powers => readPower v h i)⟩
  else none

def execute (q : Plan K) (r : Residual Goldilocks p) (γ : Fin q.d → K) (own : Bool) :
    Option (Residual Goldilocks q) := do
  let (_,v,h) ← (work q r γ own).execute
  decode q v h

theorem execute_eq (r : Residual Goldilocks p) (γ : Fin q.d → K) (own : Bool)
    (size : p.k = 2^q.d*q.k) (len : p.m = q.m+q.d)
    (pow : q.k = 2^q.m) (small : p.k < 2^64) (bits : q.d < 64) :
    execute q r γ own = some (r.shrink size len γ) := by
  let w := work q r γ own
  rw [execute,Work.execute_eq _ (fits r γ own size len pow small bits)]
  change (if q.k = q.k then
    some (Residual.mk (p := q) (fun i => extend w.result i) r.scale
      (List.ofFn (fun i : Fin w.outputHeap.terms => readTerm q.m (w.outputHeap.tensor i)))
      (List.ofFn (fun i : Fin w.outputHeap.powers => readPower w.updated w.outputHeap i)))
    else none) = _
  have x : (fun i : Fin q.k => extend w.result i) = w.result := by
    funext i
    rw [extend,dite_eq_left (show i.val < w.k from i.isLt)]
    rfl
  rw [ite_eq_left rfl,x,result_eq _ _ _ size,terms_eq _ _ _ len,powers_eq]
  rfl

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
