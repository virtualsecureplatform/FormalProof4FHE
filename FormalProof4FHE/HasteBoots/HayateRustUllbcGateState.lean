module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGate

@[expose] public section
/-!
# Temporary locals of the prepared verifier are dead after the gate test
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGateState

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
def write (h : Heap) (d : Nat) (v : Datum := .vacant) :=
  HayateRustUllbcStore.replace h (.localSlot d) v

def temp (h : Heap) (d : Datum) (n : Nat) (b : Bool) :=
  let first := write (write (write (write (write h 0) 15) 4) 5) 6
  let second := write (write (write first 6 d) 6) 5 (.bits n)
  let third := write (write (write second 6) 5) 4 (.bits b.toNat)
  write third 4

def data (s : Surface) (x : Input) : Datum :=
  match s with
  | .wired17 => .pointer (.field (.root (.allocation 2)) (.adt 16 none) 1) none
  | _ => pointer 2 (some x.rows.length)

theorem shape (many : s ≠ .direct16) :
    selected s a x b = temp (start s false a x) (data s x) (x.size s) b := by
  cases s <;> cases b <;> first | contradiction | rfl

theorem clear (many : s ≠ .direct16) :
    selected s a x b = start s false a x := by
  rw [shape many]
  funext r
  by_cases h₄ : r = .localSlot 4
  · subst r; cases s <;> rfl
  by_cases h₅ : r = .localSlot 5
  · subst r; cases s <;> rfl
  by_cases h₆ : r = .localSlot 6
  · subst r; cases s <;> rfl
  by_cases h₁₅ : r = .localSlot 15
  · subst r; cases s <;> rfl
  by_cases h₀ : r = .localSlot 0
  · subst r; cases s <;> rfl
  simp only [temp,write,HayateRustUllbcStore.replace,h₄,h₅,h₆,h₁₅,h₀,ite_false]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGateState
