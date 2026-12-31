module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakStream
public import FormalProof4FHE.HasteBoots.HayateSwitchXofAll

@[expose] public section
/-! The initial 1,536 u64 draws and the unbounded continuation read
from the same SHAKE256 stream at the draw-domain input. No assumption
on the number of rejected words is needed for the identities. -/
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
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Keccak

open Wire.Replay
open InputIndexedOracle (World)
open Registry (shakeInput)

/-- The projected protocol uses only the SHAKE coordinates. -/
def world : World
  | .inl (xs,i) => output xs i
  | .inr _ => 0

def words (d : Digest) (j : ℕ) := blockWord (shakeInput d) j

def feed : Feed :=
  Single.Packed.stream (fun d j => words d (responseWords+j))
    (fun d i => output (shakeInput d) i.val)

theorem word_eq_stream (d : Digest) (j : ℕ) :
    Single.Xof.word world d j = words d j := by
  funext b
  exact word_bytes (shakeInput d) j b

theorem first (d : Digest) (j : Fin responseWords) :
    NativeAtomicIndexLaw.blocks responseWords (feed.first d) j = words d j.val := by
  funext b
  rw [NativeAtomicIndexLaw.blocks_apply]
  exact word_bytes (shakeInput d) j.val b

theorem feed_eq : Single.Xof.feed world = feed := by
  have ht : Single.Xof.tail world = fun d j => words d (responseWords+j) := by
    funext d j
    exact word_eq_stream _ _
  unfold Single.Xof.feed feed
  rw [ht]
  apply congrArg (Single.Packed.stream _)
  funext d i
  simp only [InputIndexedOracle.block,Nat.zero_add]
  rfl

theorem hash_eq : Single.Xof.hash world = shake256 := by
  funext xs
  rw [digest_eq]
  funext i
  simp only [Single.Xof.hash,InputIndexedOracle.block,Nat.zero_add]
  rfl

theorem draws_eq (d : Digest) (n : ℕ) :
    Single.Xof.scanned world d n = (List.range n).map (words d) := by
  rw [Single.Xof.scanned,show Single.Xof.word world d = words d from
    funext (word_eq_stream d)]
  rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
