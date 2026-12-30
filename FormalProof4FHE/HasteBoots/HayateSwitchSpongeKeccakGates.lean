module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakTruth
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeKeccakHelpers

@[expose] public section
/-! The wrappers execute their release bodies. The intrinsic services
use the specialization arguments pinned by the source checker.
Only the two lookup tables need to be simplified for the round proof. -/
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

abbrev Gate := Word → Word → Word → Word

structure Gates where
  xor3 : Gate
  choose : Gate

def truth : Gates := ⟨ternary 0x96,ternary 0xd2⟩

def logic : Gates := ⟨fun a b c => a ^^^ b ^^^ c,fun a b c => a ^^^ (~~~b &&& c)⟩

theorem truth_eq : truth = logic := by
  unfold truth logic
  congr 1
  · funext a b c
    exact xor_bits a b c
  · funext a b c
    exact chi_bits a b c

def apply3 (op : Gate) (a b c : Vec) : V Word :=
  simd fun i => op (a i) (b i) (c i)

def rol (r : ℕ) (a : Vec) : V Word := simd fun i => (a i).rotateLeft r

def primitive (g : Gates) (id : ℕ) (xs : List (V Word)) : Option (V Word) :=
  match id,xs with
  | 743,[.custom (.simd a),.custom (.simd b)] => some (simd fun i => a i ^^^ b i)
  | 833,[.word c] => some (simd fun _ => BitVec.ofNat 64 c)
  | 849,[.custom (.simd a),.custom (.simd b),.custom (.simd c)] =>
    some (apply3 g.xor3 a b c)
  | 874,[.custom (.simd a),.custom (.simd b),.custom (.simd c)] =>
    some (apply3 g.choose a b c)
  | 850,[.custom (.simd a)] => some (rol 1 a)
  | 851,[.custom (.simd a)] => some (rol 62 a)
  | 852,[.custom (.simd a)] => some (rol 28 a)
  | 853,[.custom (.simd a)] => some (rol 27 a)
  | 854,[.custom (.simd a)] => some (rol 36 a)
  | 855,[.custom (.simd a)] => some (rol 44 a)
  | 856,[.custom (.simd a)] => some (rol 6 a)
  | 857,[.custom (.simd a)] => some (rol 55 a)
  | 858,[.custom (.simd a)] => some (rol 20 a)
  | 859,[.custom (.simd a)] => some (rol 3 a)
  | 860,[.custom (.simd a)] => some (rol 10 a)
  | 861,[.custom (.simd a)] => some (rol 43 a)
  | 862,[.custom (.simd a)] => some (rol 25 a)
  | 863,[.custom (.simd a)] => some (rol 39 a)
  | 864,[.custom (.simd a)] => some (rol 41 a)
  | 865,[.custom (.simd a)] => some (rol 45 a)
  | 866,[.custom (.simd a)] => some (rol 15 a)
  | 867,[.custom (.simd a)] => some (rol 21 a)
  | 868,[.custom (.simd a)] => some (rol 8 a)
  | 869,[.custom (.simd a)] => some (rol 18 a)
  | 870,[.custom (.simd a)] => some (rol 2 a)
  | 871,[.custom (.simd a)] => some (rol 61 a)
  | 872,[.custom (.simd a)] => some (rol 56 a)
  | 873,[.custom (.simd a)] => some (rol 14 a)
  | _,_ => none

def dispatch (g : Gates) (id : ℕ) (xs : List (V Word)) : Option (V Word) :=
  let run (p : Body) := Code.evaluate (Code.plain (primitive g)) p 2 xs
  match id with
  | 807 => run Code.keccakXor
  | 832 => run Code.keccakChi
  | 808 => run Code.keccakRotate1
  | 809 => run Code.keccakRotate62
  | 810 => run Code.keccakRotate28
  | 811 => run Code.keccakRotate27
  | 812 => run Code.keccakRotate36
  | 813 => run Code.keccakRotate44
  | 814 => run Code.keccakRotate6
  | 815 => run Code.keccakRotate55
  | 816 => run Code.keccakRotate20
  | 817 => run Code.keccakRotate3
  | 818 => run Code.keccakRotate10
  | 819 => run Code.keccakRotate43
  | 820 => run Code.keccakRotate25
  | 821 => run Code.keccakRotate39
  | 822 => run Code.keccakRotate41
  | 823 => run Code.keccakRotate45
  | 824 => run Code.keccakRotate15
  | 825 => run Code.keccakRotate21
  | 826 => run Code.keccakRotate8
  | 827 => run Code.keccakRotate18
  | 828 => run Code.keccakRotate2
  | 829 => run Code.keccakRotate61
  | 830 => run Code.keccakRotate56
  | 831 => run Code.keccakRotate14
  | _ => primitive g id xs

theorem xor3_eq (a b c : Vec) :
    dispatch truth 807 [simd a,simd b,simd c] =
      some (simd fun i => a i ^^^ b i ^^^ c i) := by
  rw [truth_eq]
  rfl

theorem choose_eq (a b c : Vec) :
    dispatch truth 832 [simd a,simd b,simd c] =
      some (simd fun i => a i ^^^ (~~~(b i) &&& c i)) := by
  rw [truth_eq]
  rfl

end Keccak

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
