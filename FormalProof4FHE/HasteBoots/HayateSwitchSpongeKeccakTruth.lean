module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeSpec

@[expose] public section
/-! Each SIMD ternary instruction reads a bit of its immediate for
all 64 positions. The most significant selector is the first input.
The identities below justify both immediates for arbitrary words. -/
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

abbrev Word := BitVec 64
abbrev Vec := Vector Word
abbrev Matrix := State Word

def selector (a b c : Bool) := 4 * a.toNat + 2 * b.toNat + c.toNat

def ternary (imm : ℕ) (a b c : Word) : Word :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 =>
    imm.testBit (selector a[i.val] b[i.val] c[i.val]))).cast List.length_ofFn

theorem bit (imm : ℕ) (a b c : Word) (i : ℕ) (hi : i < 64) :
    (ternary imm a b c)[i] = imm.testBit (selector a[i] b[i] c[i]) := by
  unfold ternary
  rw [BitVec.getElem_cast,← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD,List.getElem?_ofFn,hi,dite_true,Option.getD_some]

theorem xor_bits (a b c : Word) : ternary 0x96 a b c = a ^^^ b ^^^ c := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [bit,BitVec.getElem_xor,BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem chi_bits (a b c : Word) : ternary 0xd2 a b c = a ^^^ (~~~b &&& c) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [bit,BitVec.getElem_xor,BitVec.getElem_and,BitVec.getElem_not]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
