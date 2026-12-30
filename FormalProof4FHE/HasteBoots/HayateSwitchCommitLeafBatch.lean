module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafInner
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafHash

@[expose] public section
/-! Compose all eight column iterations, hash the completed buffers,
and execute copy_from_slice into the actual borrowed output. This
argument applies for an arbitrary initial scratch array. -/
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

namespace Work
variable (x : Work) (h : HashFn) (g : Store) {j r : ℕ}

theorem filled (hj : j ≤ 8) :
    Path (vm h) p (x.loop 0 g) (j*(14+x.w*7)) (x.loop j (x.completed g j)) := by
  induction j with
  | zero =>
    rw [x.initial,zero_mul]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.succ_mul,x.more]
    exact (ih (by omega)).trans (x.column h _ hj)

def copying (v : V) : Frame := ⟨22,[(67,.ptr dst),(71,v),(dst,.vector 8 x.old)],()⟩

theorem hashing {v : V} (eq : h g = some v) :
    Path (vm h) p (x.loop 8 g) 5 (x.copying v) := by
  intro b
  let m := (x.loop 8 g).before (vm h) p b 4
  change (x.copying v).has (Code.resume 71 22 ((h g).map (·,m)))
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem copied : Path (vm h) p (x.copying (.vector 8 g)) 1
    ⟨26,[(dst,.vector 8 g)],()⟩ := by
  intro b
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem batch_eq (a : Shake.Primitive) :
    batch (batchHash a) x.lanes x.group (.vector 8 x.old) (.vector 8 g) =
      some (answers a.hash x.message) := by
  have all := x.filled (batchHash a) g (le_refl 8)
  have hashed := x.hashing (batchHash a) _ (x.hash_eq a g)
  have path := all.trans (hashed.trans (x.copied _ _))
  obtain ⟨m,hm⟩ := Entry.restart (x.start (batchHash a) g)
  obtain ⟨s,hs⟩ := Entry.restart (path m)
  change (Code.observe (vm (batchHash a)) p (Code.invoke (vm (batchHash a)) p
    (4+(8*(14+x.w*7)+(5+1))) (arguments x.lanes x.group (.vector 8 x.old) (.vector 8 g)) ())).map
    (fun r => r.2.1) = _
  rw [Code.invoke_add,hm,hs]
  rfl

end Work

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
