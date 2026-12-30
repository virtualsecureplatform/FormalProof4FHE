module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakShake
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitExecuted

@[expose] public section
/-! The release dispatcher for equal-length slices, the tagged Merkle
callback and their common 64-byte hash. Rust-representable uniform
batches take the path through the extracted permutation. -/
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

def batch (xs : List Bytes) :=
  (wide (Wide.inputs xs)).map (fun ds => List.ofFn ds)

def eight (xs : List Bytes) :=
  if xs.length = 8 ∧ Shake.same xs = true ∧ Wide.firstLen xs+136 < 2^64 then
    (batch xs).getD []
  else xs.map shake256

def adapter : Commit.Node.Tagged := fun l i v => do
  let .vector 8 f := v | none
  if ∀ j, j < 8 → (Tag.pairAt f j).isSome then
    (tagged ⟨l,i,Tag.entry f⟩).map Tag.returned
  else none

attribute [local irreducible] wide tagged Wide.execute Tag.execute f1600

theorem batch_eq : batch = Wide.batch kernel := by
  unfold batch
  rw [wide_eq]
  rfl

theorem eight_eq : eight = Wide.eight kernel := by
  unfold eight
  rw [batch_eq]
  rfl

theorem adapter_eq : adapter = Tag.adapter kernel := by
  unfold adapter
  rw [tagged_eq]
  rfl

theorem adapted : Commit.Node.Correct adapter shake256 := by
  rw [adapter_eq]
  exact Tag.adapter_correct kernel zero_mix

theorem eight_hash (xs : List Bytes) : eight xs = xs.map shake256 := by
  rw [eight_eq]
  exact Wide.eight_eq kernel xs

def api : Backend := ⟨shake256,eight,fun xs _ => eight_hash xs⟩

theorem api_eq : api = Wide.backend kernel := by
  simp only [api,Wide.backend,shake256,eight_eq]

theorem api_flat : api = Wire.Replay.backend shake256 := by
  rw [api_eq,Sponge.backend_eq]
  rfl

def dispatcher := Shake.ofBackend api

theorem dispatcher_eq : dispatcher = Wide.primitive kernel := by
  rw [dispatcher,api_eq]
  rfl

theorem representable (xs : List Bytes) (n : xs.length = 8)
    (h : Shake.same xs = true) (cap : Wide.firstLen xs < 2^63) :
    dispatcher.eight xs = (batch xs).getD [] := by
  rw [dispatcher_eq,batch_eq]
  exact Wide.representable kernel xs n h cap

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
