module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakKernel

@[expose] public section
/-! The complete SHAKE256 output stream. Each page has seventeen
little-endian u64 words and the next page starts after one permutation.
The fixed-length hash returns the first 64 bytes of this stream. -/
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

def paddedState (s : Lane Word) (xs : Bytes) : Lane Word :=
  if xs.length < 136 then kernel.absorb s (pad xs)
  else paddedState (kernel.absorb s (xs.take 136)) (xs.drop 136)
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

attribute [local irreducible] f1600 Kernel.absorb Kernel.digest

theorem finish_state (s : Lane Word) (xs : Bytes) :
    kernel.finish s xs = kernel.digest (paddedState s xs) := by
  rw [Kernel.finish,paddedState]
  split
  · rfl
  · exact finish_state _ _
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

def page (xs : Bytes) (j : ℕ) : Lane Word :=
  f1600^[j] (paddedState kernel.empty xs)

def output (xs : Bytes) (i : ℕ) : Byte :=
  encode (page xs (i/136) ⟨i%136/8,by omega⟩) ⟨i%8,by omega⟩

theorem page_zero (xs : Bytes) : page xs 0 = paddedState kernel.empty xs := rfl

theorem page_next (xs : Bytes) (j : ℕ) : page xs (j+1) = f1600 (page xs j) := by
  rw [page,Function.iterate_succ_apply',page]

theorem digest_eq (xs : Bytes) : shake256 xs = fun i => output xs i.val := by
  rw [shake256,Kernel.hash,finish_state]
  funext i
  have h : i.val < 136 := by omega
  rw [output,Nat.div_eq_of_lt h,page_zero]
  have eq : (⟨i.val%136/8,by omega⟩ : Fin 25) = ⟨i.val/8,by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt h])
  rw [eq,Kernel.digest]
  rfl

def blockWord (xs : Bytes) (j : ℕ) : Chunk :=
  encode (page xs (j/17) ⟨j%17,by omega⟩)

theorem word_bytes (xs : Bytes) (j : ℕ) (b : Fin 8) :
    output xs (8*j+b.val) = blockWord xs j b := by
  have q : (8*j+b.val)/136 = j/17 := by omega
  have w : (⟨(8*j+b.val)%136/8,by omega⟩ : Fin 25) = ⟨j%17,by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have z : (⟨(8*j+b.val)%8,by omega⟩ : Fin 8) = b := Fin.ext (by dsimp; omega)
  rw [output,q,w,z,blockWord]

theorem word_value (xs : Bytes) (j : ℕ) :
    decode (fun b => output xs (8*j+b.val)) = page xs (j/17) ⟨j%17,by omega⟩ := by
  simp only [word_bytes,blockWord,decode_encode]

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
