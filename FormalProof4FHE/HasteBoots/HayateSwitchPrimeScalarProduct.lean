module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeScalarParts

@[expose] public section
/-! The unsigned overflow test can bypass the modulus comparison.
Both correction paths return the same reduced word as the SIMD kernel. -/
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

open NativeGoldArithmetic (WideWord low highHigh highLow mulWide)
open NativeGoldSolinas (raw low2 product reduceRaw)

namespace Scalar

theorem end_product (z : WideWord) :
    Done (added z) 6 (returns (.word (reduceRaw z))) := by
  intro b
  let m := (added z).before vm body b 0
  have h : vm.run body ((added z).start b) 1 =
      Progress.atBlock (if decide (result z < product z) then 10 else 11) m := rfl
  rw [show 6 = 1+5 from rfl,Machine.run_add,h]
  change ∃ v u, vm.run body _ 5 = .returned v u ∧
    v = Cell.word (if result z < product z ∨ goldilocksModulus ≤ result z then
      sub64 (result z) goldilocksModulus else result z)
  by_cases low : result z < product z
  · rw [decide_eq_true low,ite_eq_left rfl,ite_eq_left (Or.inl low)]
    exact ⟨_,(),rfl,rfl⟩
  rw [decide_eq_false low,ite_eq_right (by decide)]
  let e : Frame := ⟨11,[],()⟩
  let k := e.before vm body m.slots 0
  have j : vm.run body (.atBlock 11 m) 1 =
      Progress.atBlock (if decide (result z ≥ goldilocksModulus) then 13 else 14) k := rfl
  rw [show 5 = 1+4 from rfl,Machine.run_add,j]
  by_cases big : goldilocksModulus ≤ result z
  · rw [decide_eq_true big,ite_eq_left rfl,ite_eq_left (Or.inr big)]
    exact ⟨_,(),rfl,rfl⟩
  rw [decide_eq_false big,ite_eq_right (by decide),ite_eq_right (by omega)]
  exact ⟨_,(),rfl,rfl⟩

theorem whole (z : WideWord) : Done (head z) 10 (returns (.word (reduceRaw z))) := by
  by_cases lt : low z < highHigh z
  · exact (end_product z).after ((borrow z lt).trans (add_middle z)) (by decide)
  · exact (end_product z).after ((keep z lt).trans (add_middle z)) (by decide)

def times (x y : Word) := Code.evaluate vm body 11 (args x y)

theorem times_eq (x y : Word) : times x y = some (item (NativeGoldSolinas.mul x y)) :=
  evaluate (enter x y) (whole (wide x y))

end Scalar

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
