module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorMask
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeVectorOps

@[expose] public section
/-! A register is eight u64 words. Comparison instructions produce
an actual mask byte. The caller passes that byte through the normal
ULLBC operand and bitwise-OR rules. We assume the intrinsic semantics
and the required CPU features. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 310000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

abbrev V := Cell Reg

def primitive (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 549,[.custom a] => some (.custom (shl ∘ a))
  | 557,[.custom a,.custom b] => some (.custom (zip plus a b))
  | 558,[.custom a,.custom b] => some (.word (Simd.compare lt a b))
  | 559,[.custom x,.word c,.custom a,.custom b] => some (.custom (select maskAdd x c a b))
  | 560,[.custom a,.custom b] => some (.word (Simd.compare ge a b))
  | 584,[.custom a] => some (.custom (shr ∘ a))
  | 585,[.custom a,.custom b] => some (.custom (zip bitAnd a b))
  | 586,[.custom a,.custom b] => some (.custom (zip minus a b))
  | 587,[.custom a,.custom b] => some (.word (Simd.compare lt b a))
  | 588,[.custom x,.word c,.custom a,.custom b] => some (.custom (select maskSub x c a b))
  | 589,[.custom a,.custom b] => some (.custom (zip mul32 a b))
  | 590,[.custom a,.custom b] => some (.custom (zip bitOr a b))
  | _,_ => none

def basic (id : ℕ) (xs : List V) : Option V :=
  match id with
  | 507 => Code.evaluate (Code.plain primitive) Code.avxAdd 6 xs
  | 508 => Code.evaluate (Code.plain primitive) Code.avxCanon 3 xs
  | 550 => Code.evaluate (Code.plain primitive) Code.avxSub 6 xs
  | 556 => Code.evaluate (Code.plain primitive) Code.avxProduct 17 xs
  | _ => primitive id xs

def E : V := .custom (dup eps)
def P : V := .custom (dup modulus)
def B : V := .custom (dup base)
def I : V := .custom (dup (word 1))

attribute [local irreducible] plus minus maskAdd maskSub lt ge dup eps base modulus
attribute [local irreducible] select zip Simd.compare

theorem addition_run (a b : Reg) :
    basic 507 [.custom a,.custom b,E] = some (.custom (zip addition a b)) := by
  let s := zip plus a b
  let t := select maskAdd s (Simd.compare lt s a) s (dup eps)
  change some (Cell.custom (select maskAdd t (Simd.compare lt t s) t (dup eps))) = _
  apply congrArg (some ∘ Cell.custom)
  funext i
  simp only [t,s,select,Simd.compare,test_mask,zip,dup,addition]

theorem subtraction_run (a b : Reg) :
    basic 550 [.custom a,.custom b,E] = some (.custom (zip subtraction a b)) := by
  let s := zip minus a b
  let t := select maskSub s (Simd.compare lt a b) s (dup eps)
  change some (Cell.custom (select maskSub t (Simd.compare lt s t) t (dup eps))) = _
  apply congrArg (some ∘ Cell.custom)
  funext i
  simp only [t,s,select,Simd.compare,test_mask,zip,dup,subtraction]

theorem canon_run (a : Reg) :
    basic 508 [.custom a,P,E] = some (.custom (canon ∘ a)) := by
  change some (Cell.custom (select maskAdd a (Simd.compare ge a (dup modulus)) a (dup eps))) = _
  apply congrArg (some ∘ Cell.custom)
  funext i
  simp only [select,Simd.compare,test_mask,dup,canon,Function.comp_apply]

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
