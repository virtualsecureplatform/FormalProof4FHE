module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitCallbacks
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitIndices

@[expose] public section
/-! Indexed parallel iteration is modeled by the result at each
destination index. In split mode all eight indices of a destination
chunk select from the same application of the deterministic callback.
An unmatched suffix retains its initial contents. -/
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

namespace Node
open WhirMultiProof (node)
open TranscriptFrame (littleEndian)

abbrev Scatter := ℕ → ℕ → Store → ℕ → Store → Option V

def byOne (f : Callback) : Scatter := fun l n src m dst =>
  collect m fun i =>
    if i < min (n/2) m then f l i (slice src (i*2) 2) (dst i)
    else some (dst i)

def byEight (f : Callback) : Scatter := fun l n src m dst =>
  collect m fun i =>
    let j := i/8
    if j < min (n/16) (m/8) then do
      let out ← f l j (slice src (j*16) 16) (slice dst (j*8) 8)
      let .vector 8 g := out | none
      pure (g (i%8))
    else some (dst i)

def shifted (xs : Children) (j r : ℕ) := xs (j*16+r)

theorem two_inputs {i n : ℕ} (xs : Children) (hi : i < n) :
    slice (crop (n*2) (digest ∘ xs)) (i*2) 2 =
      half (digest (xs (2*i))) (digest (xs (2*i+1))) := by
  apply array_congr
  intro j hj
  rw [crop_eq _ (by omega)]
  interval_cases j <;> simp [Nat.mul_comm]

theorem one_eq (H : Hash) (l n : ℕ) (xs : Children) (old : Store) (hn : n ≤ 2^32) :
    byOne (narrow H) l (n*2) (crop (n*2) (digest ∘ xs)) n old =
      some (array n (digest ∘ Layout.parents H l xs)) := by
  apply collect_eq
  intro i hi
  rw [ite_eq_left (by omega),two_inputs xs hi,narrow_eq H l i (by omega)]
  rfl

theorem sixteen {j n : ℕ} (xs : Children) (hi : j < n/8) :
    slice (crop (n*2) (digest ∘ xs)) (j*16) 16 = array 16 (digest ∘ shifted xs j) := by
  apply array_congr
  intro r hr
  rw [crop_eq _ (by omega)]
  rfl

theorem at_parent (H : Hash) (l i : ℕ) (xs : Children) :
    outputs H l (i/8*8) (shifted xs (i/8)) (i%8) = Layout.parents H l xs i := by
  unfold outputs Layout.parents shifted
  rw [show i/8*8+i%8 = i by omega,show i/8*16+2*(i%8) = 2*i by omega,
    show i/8*16+(2*(i%8)+1) = 2*i+1 by omega]

theorem eight_eq {t : Tagged} {H : Hash} (ok : Correct t H) (l n : ℕ) (xs : Children)
    (old : Store) (hl : l < 256) (hn : n ≤ 2^32) (div : 8 ∣ n) :
    byEight (wide t) l (n*2) (crop (n*2) (digest ∘ xs)) n old =
      some (array n (digest ∘ Layout.parents H l xs)) := by
  apply collect_eq
  intro i hi
  dsimp only
  rw [ite_eq_left (by omega),sixteen xs (by omega)]
  unfold slice array
  have h := wide_eq ok hl (i := i/8) (by omega) (shifted xs (i/8))
  unfold array at h
  rw [h]
  change some (crop 8 (digest ∘ outputs H l (i/8*8) (shifted xs (i/8))) (i%8)) = _
  rw [crop_eq _ (by omega),Function.comp_apply,at_parent]
  rfl

end Node

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
