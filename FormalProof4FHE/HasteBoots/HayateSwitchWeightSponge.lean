module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightBatch

@[expose] public section
/-! One complete 2048-element weight group always takes the
equal-length SHAKE path. Each message includes its tag, two u64
header fields and 256 sextic elements. The entire extracted weight
callback also works with a concrete single-lane sponge. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)

namespace Batch
variable (H : Hash) (g : ℕ) (xs : Values) (old : Buffers) (j : ℕ)

variable {W : Type} (kernel : Sponge.Kernel W)
open Sponge.Wide (firstLen primitive representable batch batch_eq)

theorem key_size (full : xs.length = 2048) (i : Fin 8) :
    (keys g xs i).length = 12330 := by
  have tag : (utf8 "hayate/prs/weight-block/v2").length = 26 := by decide +kernel
  simp only [keys,slice,blockKey,Wire.block,List.length_append,tag,
    TranscriptFrame.littleEndian_length,fields_length,List.length_map,
    List.length_take,List.length_drop,full]
  omega

theorem first_size (full : xs.length = 2048) : firstLen (messages g xs) = 12330 := by
  rw [firstLen,Shake.atOr,messages,List.getElem?_ofFn,dite_eq_left (by decide : 0 < 8)]
  exact key_size g xs full _

theorem uniform (full : xs.length = 2048) : Shake.same (messages g xs) = true := by
  rw [Shake.same,List.all_eq_true]
  intro u hu
  apply decide_eq_true
  change u.length = firstLen (messages g xs)
  rw [first_size g xs full]
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact key_size g xs full i

theorem wide_hash (full : xs.length = 2048) :
    let ys := messages g xs
    Shake.same ys = true ∧ (primitive kernel).eight ys = (batch kernel ys).getD [] ∧
      batch kernel ys = some (ys.map kernel.hash) := by
  have n : (messages g xs).length = 8 := List.length_ofFn
  have sz := first_size g xs full
  have eq := uniform g xs full
  exact ⟨eq,representable kernel _ n eq (by omega),batch_eq kernel n eq (by omega)⟩

def executeKernel (cap : V) :=
  Code.eval (vmKernel kernel encode) Code.weightBatch (6+4*8+6)
    (Code.external Code.weightBatch [cap,arg g xs] (buffers old)) []

theorem kernel_eq (cap : V) :
    executeKernel g xs old kernel cap = execute kernel.hash g xs old cap := by
  rw [executeKernel,execute,vm_eq,vmKernel_eq]

theorem kernel_result (cap : V) (full : xs.length = 2048) :
    executeKernel g xs old kernel cap = some (answer kernel.hash g xs) := by
  rw [kernel_eq,execute_eq _ _ _ _ _ full]

end Batch
end Weight
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
