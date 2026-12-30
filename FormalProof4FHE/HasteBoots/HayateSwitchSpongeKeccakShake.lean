module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakLink
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagAdapter
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideBatch

@[expose] public section
/-! Both SHAKE bodies dispatch the permutation to the release
interpreter with ternary truth tables. Their squeeze paths also
execute the extracted body. -/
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

def tagged (x : Tag.Request) : Option (Vector Digest) :=
  (Code.evaluate (install (Tag.vm kernel)) Tag.p Tag.fuel (Tag.args x)).bind Squeeze.read

def wide (xs : Vector Bytes) : Option (Vector Digest) :=
  (Code.evaluate (install (Wide.vm kernel)) Wide.p (Wide.fuel (xs 0).length)
    (Wide.args xs)).bind Squeeze.read

attribute [local irreducible] Code.evaluate run rounds f1600 install

theorem tagged_vm : install (Tag.vm kernel) = Tag.vm kernel :=
  install_eq _ (fun _ _ => rfl)

theorem wide_vm : install (Wide.vm kernel) = Wide.vm kernel :=
  install_eq _ (fun _ _ => rfl)

theorem tagged_eq : tagged = Tag.execute kernel := by
  unfold tagged
  rw [tagged_vm]
  rfl

theorem wide_eq : wide = Wide.execute kernel := by
  unfold wide
  rw [wide_vm]
  rfl

theorem tagged_hash (x : Tag.Request) :
    tagged x = some (fun i : Fin 8 => shake256 (Tag.message x i.val)) := by
  rw [tagged_eq]
  exact Tag.hash_eq kernel x zero_mix

theorem wide_hash (xs : Vector Bytes) {n : ℕ} (size : ∀ i, (xs i).length = n)
    (safe : n+136 < 2^64) : wide xs = some (fun i => shake256 (xs i)) := by
  rw [wide_eq]
  exact Wide.execute_eq kernel xs size safe

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
