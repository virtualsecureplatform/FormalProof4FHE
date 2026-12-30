module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedFinal

@[expose] public section
/-! Lift the carry calculation to the eight hardware lanes. Both
middle-word comparisons produce packed masks, which are joined
before the top register is written. -/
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

def carry (s : Tris) (l h : Reg) (one : Reg) : Tris :=
  let u := zip plus s.1 l
  let t := zip plus s.2.1 h
  let v := select maskAdd t (Simd.compare lt u s.1) t one
  let c := Simd.compare lt t s.2.1 ||| Simd.compare lt v t
  (u,v,select maskAdd s.2.2 c s.2.2 one)

theorem carry_get (s : Tris) (l h : Reg) (i : Lane) :
    get (carry s l h (dup (word 1))) i =
      accumulate (get s i) (l i,h i) := by
  simp only [get,carry,accumulate,zip,select,Simd.compare,test_mask,test_or,dup]

def addProduct (s : Tris) (a b : Reg) :=
  carry s (lo a b) (hi a b) (dup (word 1))

theorem addProduct_get (s : Tris) (a b : Reg) (i : Lane) :
    get (addProduct s a b) i = step (get s i) (a i) (b i) := by
  rw [addProduct,carry_get]
  rfl

theorem addProduct_value (s : Tris) (a b : Reg) (i : Lane)
    (cap : amount (get s i) + (a i).val*(b i).val < 2^192) :
    amount (get (addProduct s a b) i) = amount (get s i) + (a i).val*(b i).val := by
  rw [addProduct_get,step_exact _ _ _ cap]

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
