module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakFeed

@[expose] public section
/-! Rejection sampling has a value exactly when a finite prefix
suffices. Indices use the initial words without rejection and their
sorted distinct positions agree with the byte reader. -/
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

open Wire.Replay PublicCoin
open Registry (shakeInput)

theorem fields {n : ℕ} {U : Type} [Fintype U] [Nonempty U] (d : Digest)
    (room : 32 * (n*6) + 320 ≤ 31 * responseWords) (e : (Fin n → HayateGoldSix.K) ≃ U) (u : U) :
    feed.get (fieldSampler room e).read d = some u ↔
      ∃ (r : Fin (n*6) → NativeFields.Goldilocks) (j : ℕ),
        List.ofFn r <+: Stream.keep ((List.range j).map (words d)) ∧
        e (CanonicalExtensionSampler.assemble HayateGoldSix.basis r) = u := by
  rw [← feed_eq,Single.Xof.feed_eq world 0,Single.Xof.fields]
  simp only [draws_eq]
  rfl

def readPrefix (d : Digest) (k : ℕ) : Fin k → Byte := fun i => output (shakeInput d) i.val

theorem readPrefix_eq (d : Digest) (k : ℕ) :
    InputIndexedOracle.block world (shakeInput d) 0 k = readPrefix d k := by
  funext i
  rw [InputIndexedOracle.block,Nat.zero_add]
  rfl

def indices (d : Digest) (t n b : ℕ) (eq : n = 2^b) : Fin t → Fin n :=
  fun j => Fin.cast eq.symm (NativeIndexRequest.typedDraws b t (readPrefix d (t*8)) j)

theorem drawn (d : Digest) (t n b : ℕ) (num : t ≤ responseWords) (eq : n = 2^b) (bits : b ≤ 64) :
    feed.get (drawSampler t n b num eq bits).read d = some (indices d t n b eq) := by
  rw [← feed_eq,Single.Xof.feed_eq world 0,Single.Xof.draw]
  unfold Single.Xof.indices
  rw [readPrefix_eq]
  rfl

theorem sorted (d : Digest) (t n b : ℕ) (eq : n = 2^b) :
    positions (indices d t n b eq) =
      NativeIndexRequest.distinct (NativeIndexRequest.ordered n t (List.ofFn (readPrefix d (t*8)))) := by
  have h := Single.Xof.sorted world d t n b eq
  unfold InputIndexedOracle.bytes Single.Xof.indices at h
  rw [readPrefix_eq] at h
  exact h

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
