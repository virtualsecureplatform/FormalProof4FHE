module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReplayed
public import FormalProof4FHE.HasteBoots.HayateProfileBytes

@[expose] public section
/-! Projected PBS descriptor, setup preimages and the two pairs of matrix contexts in Rust role order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (World Byte)
open NativeTranscript (utf8)
open Wire (Bytes)
open Wire.Replay.Single.Xof (hash)
open HayatePayload (ordinal)
open HayateProfileBytes (text products words tag)
open TranscriptFrame (littleEndian)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1024

variable {L : ℕ} {a : Setup} {w : World}

namespace Inventory

abbrev Tags := Digest × Digest

def roles := [[18,8,210,0,0],[21,8,0,0,0],[8,8,210,0,0],[11,8,0,0,0]]

def spec := ordinal 5 ++ roles.flatMap HayateSetupBytes.params ++ ordinal 4 ++ [0]

/-- Bincode fields before the optional projected-code digests. -/
def base := ordinal 5 ++ spec ++ text HayateParameterLog.modulus ++ ordinal 6 ++
  words ordinal ++ text HayateSetupBytes.suite ++ text (utf8 "hayate-prs-batchfold-v1") ++ [0,0]

def suffix (t : Tags) : Bytes := [1] ++ List.ofFn t.1 ++ List.ofFn t.2

def descriptor (t : Tags) := base ++ suffix t

def preimage (t : Tags) := tag ++ descriptor t

def context (id : Digest) (t : Tags) (i : Fin 4) :=
  utf8 "hayate/prs/matrix/v1" ++ List.ofFn id ++ List.ofFn (if i.val < 2 then t.1 else t.2) ++
    littleEndian 8 i.val

theorem descriptor_inj : Function.Injective descriptor := by
  intro t u eq
  have pair := List.append_inj (List.append_cancel_left eq)
    (by simp only [List.length_append,List.length_ofFn])
  exact Prod.ext (List.ofFn_injective (List.append_cancel_left pair.1)) (List.ofFn_injective pair.2)

theorem context_inj (id : Digest) (t : Tags) : Function.Injective (context id t) := by
  intro i j eq
  have h := (List.append_inj eq (by simp only [List.length_append,List.length_ofFn])).2
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem base_length : base.length = 305 := by decide +kernel

theorem preimage_length (t : Tags) : (preimage t).length = 465 := by
  simp only [preimage,descriptor,suffix,List.length_append,base_length,List.length_ofFn]
  decide +kernel

theorem context_length (id : Digest) (t : Tags) (i : Fin 4) :
    (context id t i).length = 156 := by
  simp only [context,List.length_append,List.length_ofFn,TranscriptFrame.littleEndian_length]
  decide +kernel

theorem preimage_fits (L : ℕ) (t : Tags) : fits L (preimage t) := by
  unfold fits
  rw [preimage_length]
  omega

theorem context_fits (L : ℕ) (id : Digest) (t : Tags) (i : Fin 4) :
    fits L (context id t i) := by
  unfold fits
  rw [context_length]
  omega

theorem code_fits (L : ℕ) (a : Setup) (b : Bool) : fits L (Wire.Replay.Parameters.bytes a b) := by
  unfold fits
  rw [Wire.Replay.Parameters.size]
  split <;> omega

end Inventory

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
