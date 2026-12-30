module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedOps

@[expose] public section
/-! The vector product returns two separate registers. Link both
of them at their Rust tuple offsets before any high word is reduced. -/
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

def pair (x : V) : Option (Reg × Reg) :=
  match x.field 0,x.field 1 with
  | .custom a,.custom b => some (a,b)
  | _,_ => none

def lo (a b : Reg) : Reg := fun i => (product (a i) (b i)).1
def hi (a b : Reg) : Reg := fun i => (product (a i) (b i)).2

def full (a b : Reg) :=
  (basic 556 [.custom a,.custom b,E,B]).bind pair

theorem full_run (a b : Reg) : full a b = some (lo a b,hi a b) := by
  let p := zip mul32 a b
  let q := zip mul32 a (shr ∘ b)
  let r := zip mul32 (shr ∘ a) b
  let s := zip mul32 (shr ∘ a) (shr ∘ b)
  let m := zip plus (zip plus q (shr ∘ p)) r
  let x := zip bitOr (zip bitAnd p (dup eps)) (shl ∘ m)
  let t := zip plus s (shr ∘ m)
  let y := select maskAdd t (Simd.compare lt m r) t (dup base)
  change some (x,y) = _
  refine congrArg some (Prod.ext ?_ ?_)
  · funext i
    simp only [x,m,p,q,r,zip,dup,lo,product,Function.comp_apply]
  · change y = hi a b
    funext i
    simp only [y,t,m,p,q,r,s,select,Simd.compare,test_mask,zip,dup,hi,
      product,Function.comp_apply]

theorem full_value (a b : Reg) (i : Lane) :
    (lo a b i).val + 2^64*(hi a b i).val = (a i).val * (b i).val :=
  product_exact _ _

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
