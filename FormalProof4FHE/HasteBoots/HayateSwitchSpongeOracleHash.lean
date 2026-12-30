module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOracleKernel

@[expose] public section
/-! Extensional correctness of the symbolic interpretation for
arbitrarily long strings, including empty strings and exact multiples
of the rate. The tree contract follows by executing the tagged body. -/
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

namespace Symbolic

variable (H : Hash)

theorem finish (s : Lane Term) (xs : Bytes) :
    (ideal H).finish s xs = H (previous s ++ xs) := by
  rw [Kernel.finish]
  split
  · next h => rw [absorb H _ _ (pad_length h),read]
  · next h =>
    have size : (xs.take 136).length = 136 := by rw [List.length_take]; omega
    rw [finish _ (xs.drop 136),absorb H _ _ size]
    change H ((previous s ++ xs.take 136) ++ xs.drop 136) = _
    rw [List.append_assoc,List.take_append_drop]
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem hash_eq : (ideal H).hash = H := by
  funext xs
  rw [Kernel.hash,finish]
  rfl

def tagged := Tag.adapter (ideal H)

theorem tagged_correct : Commit.Node.Correct (tagged H) H := by
  have h := Tag.adapter_correct (ideal H) (zero H)
  rw [hash_eq H] at h
  exact h

end Symbolic

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
