module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedCarry

@[expose] public section
/-! Three distinct caller slots immediately follow the 45 locals of
mac_192_8x. Observe all three written registers only at the normal
return. The result includes the bitwise OR in the Rust body. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

attribute [local irreducible] plus minus maskAdd maskSub lt ge dup eps base modulus
attribute [local irreducible] select zip Simd.compare word bitAnd bitOr mul32 shr shl

def macVM := Code.plain kernel

def observed (o : Progress Reg Unit) : Option Tris := do
  let .atBlock pc m := o | none
  let some ⟨_,ops,.ret⟩ := Code.avxMac.blocks.find? (fun b => b.number == pc) | none
  let b := Bank.update macVM.globals m.slots ops
  let .custom l := b 45 | none
  let .custom h := b 46 | none
  let .custom k := b 47 | none
  pure (l,h,k)

def macArgs (s : Tris) (a b : Reg) (eps two one : V) : List V :=
  [.ptr 45,.ptr 46,.ptr 47,.custom a,.custom b,eps,two,one] ++
    List.replicate 36 .empty ++ [.custom s.1,.custom s.2.1,.custom s.2.2]

def mac (s : Tris) (a b : Reg) (eps two one : V) :=
  observed (Code.invoke macVM Code.avxMac 8 (macArgs s a b eps two one) ())

theorem mac_run (s : Tris) (a b : Reg) :
    mac s a b E B I = some (addProduct s a b) := by
  let args := macArgs s a b E B I
  let m := Code.before macVM Code.avxMac 0 args ()
  have first : Code.invoke macVM Code.avxMac 1 args () = Code.resume 11 2
      ((kernel 556 [.custom a,.custom b,E,B]).map (·,m)) := by rfl
  rw [kernel_product] at first
  rw [mac,Code.invoke_add _ _ 1 7,first]
  rfl

theorem mac_value (s : Tris) (a b : Reg) (i : Lane)
    (cap : amount (get s i) + (a i).val*(b i).val < 2^192) :
    (mac s a b E B I).map (fun out => amount (get out i)) =
      some (amount (get s i) + (a i).val*(b i).val) := by
  rw [mac_run,Option.map_some,addProduct_value _ _ _ _ cap]

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
