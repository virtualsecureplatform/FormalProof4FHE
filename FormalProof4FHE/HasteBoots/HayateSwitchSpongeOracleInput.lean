module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeTagAdapter

@[expose] public section
/-! Ideal-byte-oracle interpretation, separate from concrete
word semantics. The delimiter is recoverable even if the message
itself ends in zeros. The rate is reconstructed from the 17 word
operands, with no reference to the original caller's byte slice. -/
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

def strip (xs : Bytes) : Bytes :=
  match xs.reverse with
  | [] => []
  | z :: rest =>
    if z = 159 then rest.reverse else (rest.dropWhile (· == 0)).tail.reverse

theorem strip_pad (xs : Bytes) : strip (pad xs) = xs := by
  unfold pad
  split
  · simp [strip]
  · simp [strip,show (128 : Byte) ≠ 159 by decide]

def assemble (f : Fin 17 → Chunk) : Bytes :=
  List.ofFn fun i : Fin 136 => f ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩

theorem assemble_eq (xs : Bytes) (n : xs.length = 136) :
    assemble (fun w => pageWord xs w.val) = xs := by
  unfold assemble
  apply List.ext_getElem
  · rw [List.length_ofFn,n]
  intro i _ hi
  simp only [List.getElem_ofFn,pageWord,show i/8*8+i%8 = i by omega,List.getElem?_eq_getElem hi,Option.getD_some]

def extractWord (d : Digest) (w : Fin 25) : Chunk := fun i =>
  if h : w.val*8+i.val < 64 then d ⟨w.val*8+i.val,h⟩ else 0

theorem extract_eq (d : Digest) (i : Fin 64) :
    extractWord d ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ = d i := by
  rw [extractWord,dite_eq_left (by dsimp; omega)]
  apply congrArg d
  exact Fin.ext (by dsimp; omega)

end Symbolic

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
