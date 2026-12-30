module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeTailState

@[expose] public section
/-! Register casts preserve the four canonical words in lane order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

namespace Tail
variable (q : Pass) (last : Bool) (i : ℕ)

theorem cast_four (a b c d : Word) :
    reg (four a.val b.val c.val d.val) = packed (four a b c d) := by
  apply congrArg reg
  funext j
  fin_cases j <;> rfl

theorem cast_swap (a : Pack) :
    reg (Gather.swap12 (bits a)) = packed (Gather.swap12 a) := by
  apply congrArg reg
  funext j
  fin_cases j <;> rfl

theorem permute_pair (a b : Pack) :
    Gather.shuffle (if last then Code.interleave1 else Code.interleave2) (bits a) (bits b) =
      some (two (packed (pick last a b)) (packed (other last a b))) := by
  cases last
  · rw [ite_eq_right (by decide),Gather.interleave2_eq]
    refine congrArg some (congrArg₂ two (congrArg reg ?_) (congrArg reg ?_))
    all_goals funext j; fin_cases j <;> rfl
  · rw [ite_eq_left rfl,Gather.interleave1_eq]
    refine congrArg some (congrArg₂ two (congrArg reg ?_) (congrArg reg ?_))
    all_goals funext j; fin_cases j <;> rfl

end Tail

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
