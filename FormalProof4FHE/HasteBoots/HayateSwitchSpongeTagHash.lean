module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagResult
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeSpec

@[expose] public section
/-! For every lane function with a left zero for mixing, the
extracted tagged path computes the single-lane sponge on the
ordinary serialized Merkle preimage. This includes actual bytewise
XOR with any choice of a 25-word permutation. -/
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

namespace Tag

variable (k : Kernel W) (x : Request) (g : Grid W) {i j : ℕ}

theorem pad_eq (j : ℕ) : pad (message x j) = padded x j := by
  simp [pad,padded,message,WhirMultiProof.node_length]

theorem readWord (i : Fin 8) (w : Fin 25) (hw : w.val < 17) :
    chunk (rows (W := W) x 8 i.val) (w.val*8) = pageWord (padded x i.val) w.val := by
  funext b
  exact good x i.isLt (w.val*8+b.val) (by rw [length]; omega)

theorem absorbed_lane (hz : k.ZeroMix) (i : Fin 8) :
    Sponge.lane (k.step (absorbed k (rows x 8) 17)) i = k.absorb k.empty (padded x i.val) := by
  rw [step_lane,Kernel.absorb]
  apply congrArg k.permute
  funext w
  rw [Sponge.lane,absorbed]
  by_cases h : w.val < 17
  · rw [ite_eq_left h,ite_eq_left h,Kernel.empty,hz,gathered,readWord x i w h]
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

theorem result_eq (hz : k.ZeroMix) (i : Fin 8) :
    result k x i = k.hash (message x i.val) := by
  have bound : (message x i.val).length < 136 := by rw [message,WhirMultiProof.node_length]; decide
  rw [result,output_lane,absorbed_lane k x hz,Kernel.hash,Kernel.finish,
    ite_eq_left bound,pad_eq]

theorem hash_eq (hz : k.ZeroMix) :
    execute k x = some (fun i : Fin 8 => k.hash (message x i.val)) := by
  rw [execute_eq]
  exact congrArg some (funext (result_eq k x hz))

theorem concrete_eq (perm : Lane Chunk → Lane Chunk) :
    execute (concrete perm) x = some (fun i : Fin 8 => (concrete perm).hash (message x i.val)) :=
  hash_eq _ x (concrete_zero perm)

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
