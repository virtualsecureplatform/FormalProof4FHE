module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeGather

@[expose] public section
/-! A one-lane specification of SHAKE256 with a supplied word
kernel. It absorbs a separate padding block after a whole number of
rate blocks. A 135-byte suffix combines both markers in one byte. -/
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

def pad (xs : Bytes) : Bytes :=
  if xs.length = 135 then xs ++ [159]
  else xs ++ [31] ++ List.replicate (134-xs.length) 0 ++ [128]

theorem pad_length {xs : Bytes} (h : xs.length < 136) : (pad xs).length = 136 := by
  unfold pad
  split <;> simp only [List.length_append,List.length_replicate,List.length_singleton] <;> omega

def pageWord (xs : Bytes) (w : ℕ) : Chunk := fun b => xs[w*8+b.val]?.getD 0

def Kernel.empty (k : Kernel W) : Lane W := fun _ => k.zero

def Kernel.absorb (k : Kernel W) (s : Lane W) (xs : Bytes) : Lane W :=
  k.permute fun w => if w.val < 17 then k.mix (s w) (k.load (pageWord xs w.val)) else s w

def Kernel.digest (k : Kernel W) (s : Lane W) : Digest := fun i =>
  k.store (s ⟨i.val/8,by omega⟩) ⟨i.val%8,by omega⟩

def Kernel.finish (k : Kernel W) (s : Lane W) (xs : Bytes) : Digest :=
  if xs.length < 136 then k.digest (k.absorb s (pad xs))
  else k.finish (k.absorb s (xs.take 136)) (xs.drop 136)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

def Kernel.hash (k : Kernel W) : Hash := k.finish k.empty

def Kernel.ZeroMix (k : Kernel W) := ∀ a, k.mix k.zero a = a

def lane (s : State W) (i : Fin 8) : Lane W := fun w => s w.val i

theorem output_lane (k : Kernel W) (s : State W) (i : Fin 8) :
    k.output s i = k.digest (lane s i) := rfl

theorem step_lane (k : Kernel W) (s : State W) (i : Fin 8) :
    lane (k.step s) i = k.permute (lane s i) := by
  funext w
  change (if h : w.val < 25 then k.permute _ ⟨w.val,h⟩ else k.zero) = _
  rw [dite_eq_left w.isLt]
  rfl

def concrete (perm : Lane Chunk → Lane Chunk) : Kernel Chunk where
  zero := fun _ => 0
  load := id
  store := id
  mix := fun a b i => Fin.xor (a i) (b i)
  permute := perm

theorem concrete_zero (perm : Lane Chunk → Lane Chunk) : (concrete perm).ZeroMix := by
  intro a
  funext i
  apply Fin.ext
  change (0 ^^^ (a i).val) % 256 = _
  rw [Nat.zero_xor,Nat.mod_eq_of_lt (a i).isLt]

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
