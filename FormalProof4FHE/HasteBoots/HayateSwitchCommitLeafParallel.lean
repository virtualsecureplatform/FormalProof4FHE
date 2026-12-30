module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitLeafBatch

@[expose] public section
/-! Disjoint chunks of eight leaves are a pointwise map on the
output. Each chunk is evaluated with the captured row matrix.
Reusing any eight-buffer scratch array gives the same result as
initializing a new one. -/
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

abbrev Parallel := V → V → ℕ → Store → Option V

def output (a : Shake.Primitive) (rows : V) (n : ℕ) (old : Store) (temp : V) :=
  collect n fun i =>
    if i/8 < n/8 then do
      let chunk ← batch (batchHash a) rows (i/8) (slice old (i/8*8) 8) temp
      let .vector 8 f := chunk | none
      pure (f (i%8))
    else some (old i)

def parallel (a : Shake.Primitive) : Parallel := fun init rows n old => do
  let temp ← buffers init
  output a rows n old temp

structure Valid {w : ℕ} (n : ℕ) (c : ℕ → Column w) : Prop where
  count : 0 < w
  cap : 24+8*w < 2^63
  aligned : 8 ∣ n
  fits : n < 2^64
  canon : ∀ i, i < n → ∀ r, goldCanonical (c i r) = (c i r).val

variable {n w : ℕ} {c : ℕ → Column w}

def inputs (n : ℕ) (c : ℕ → Column w) : V := .vector w (Rows.matrix n c)
def leaves (H : Hash) (c : ℕ → Column w) : Store := fun i => digest (H (leaf i (c i)))

theorem output_eq (a : Shake.Primitive) (v : Valid n c) (old temp : Store) :
    output a (inputs n c) n old (.vector 8 temp) = some (array n (leaves a.hash c)) := by
  apply collect_eq
  intro i hi
  have := v.aligned
  rw [ite_eq_left (by omega)]
  let x : Work := ⟨w,n,c,i/8,crop 8 (fun r => old (i/8*8+r)),by omega,v.fits,v.canon⟩
  have eq := x.batch_eq temp a
  change batch (batchHash a) (inputs n c) (i/8) (slice old (i/8*8) 8) (.vector 8 temp) =
    some (answers a.hash x.message) at eq
  rw [eq]
  change some (crop 8 (digest ∘ a.hash ∘ x.message) (i%8)) = _
  rw [crop_eq _ (by omega)]
  have loc : x.index (i%8) = i := by change i/8*8+i%8 = i; omega
  rw [Function.comp_apply,Function.comp_apply,Work.message,loc]
  rfl

theorem parallel_eq (a : Shake.Primitive) (v : Valid n c) (old : Store) :
    parallel a (inputs n c) (inputs n c) n old = some (array n (leaves a.hash c)) := by
  unfold parallel
  have start : buffers (inputs n c) = some fresh := buffers_eq _ _ v.cap
  rw [start]
  exact output_eq a v old _

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
