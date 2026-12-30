module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafState

@[expose] public section
/-! The eight immutable byte slices are passed to the extracted hash
adapter in buffer order. The result is a digest per slice and the
adapter sees precisely these eight preimages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Leaf
open NativeFieldRepresentation
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)

def messages (f : Store) : List Bytes :=
  List.ofFn fun j : Fin 8 => (Node.message (f j.val)).getD []

def batchHash (a : Shake.Primitive) : HashFn := fun f => do
  let (ys,_) ← Shake.execute a (messages f)
  pure (array 8 fun j => (ys[j]?.map digest).getD .empty)

def answers (H : Hash) (xs : ℕ → Bytes) := array 8 (digest ∘ H ∘ xs)

theorem batchHash_eq (a : Shake.Primitive) (f : Store) (xs : ℕ → Bytes)
    (ok : ∀ j, j < 8 → f j = bytes (xs j)) :
    batchHash a f = some (answers a.hash xs) := by
  have length : (messages f).length = 8 := List.length_ofFn
  rw [batchHash,Shake.execute_eq,ite_eq_left length]
  apply congrArg some
  apply array_congr
  intro j hj
  rw [List.getElem?_map,messages,List.getElem?_ofFn,dite_eq_left hj,ok j hj]
  rfl

namespace Work
variable (x : Work)

def completed (f : Store) (k : ℕ) : Store :=
  fun j => if j < k then bytes (x.message j) else f j

theorem initial (f : Store) : x.completed f 0 = f := by
  funext j
  simp [completed]

theorem more (f : Store) (k : ℕ) :
    x.completed f (k+1) = put (x.completed f k) k (x.message k) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [completed,put]
  · simp [completed,put,h,show j < k+1 ↔ j < k by omega]

theorem hash_eq (a : Shake.Primitive) (f : Store) :
    batchHash a (x.completed f 8) = some (answers a.hash x.message) :=
  batchHash_eq a _ _ fun _ lt => ite_eq_left lt

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
