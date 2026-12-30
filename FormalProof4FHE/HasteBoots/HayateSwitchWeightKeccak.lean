module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakFile
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightSponge

@[expose] public section
/-! One dense 2048-element callback, including the eight independent
12,330-byte SHAKE inputs and all their Keccak invocations. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight.Batch

variable (g : ℕ) (xs : Values) (old : Buffers)

def keccakVM :=
  vmWith (fun buf => Shake.execute Sponge.Keccak.dispatcher (List.ofFn buf)) encode

def keccakRun (cap : V) :=
  Code.eval keccakVM Code.weightBatch (6+4*8+6)
    (Code.external Code.weightBatch [cap,arg g xs] (buffers old)) []

theorem via_keccak : via Sponge.Keccak.api = keccakRun := rfl

theorem keccak_result (cap : V) (full : xs.length = 2048) :
    keccakRun g xs old cap = some (answer Sponge.Keccak.shake256 g xs) := by
  unfold keccakRun keccakVM
  rw [Sponge.Keccak.dispatcher_eq]
  exact kernel_result _ _ _ _ _ full

theorem keccak_hash (full : xs.length = 2048) :
    let ys := messages g xs
    Shake.same ys = true ∧
      Sponge.Keccak.dispatcher.eight ys = (Sponge.Keccak.batch ys).getD [] ∧
      Sponge.Keccak.batch ys = some (ys.map Sponge.Keccak.shake256) := by
  rw [Sponge.Keccak.dispatcher_eq,Sponge.Keccak.batch_eq]
  exact wide_hash _ _ _ full

end Weight.Batch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
