module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideCall
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeMultiply

@[expose] public section
/-! All 60 normal blocks of goldilocks_ext6_mul, including each
constant bounds check and the order of the six returned words. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

def product (a b : Sextic) : Option V :=
  Code.evaluate (Code.plain calls) Code.goldProduct 60 [row a,row b]

theorem product_field (a b : Sextic) (k : Fin 6) :
    (product a b).map (fun c => field c k) = some (.word (multiply a b k).val) := by
  rw [product,calls_eq]
  fin_cases k <;> rfl

theorem product_run (a b : Sextic) :
    ∃ c, product a b = some c ∧ unpackRow c = multiply a b := by
  have ok := product_field a b
  cases e : product a b with
  | none => have h := ok 0; rw [e] at h; cases h
  | some c =>
    refine ⟨c,rfl,unpack_eq _ _ fun k => ?_⟩
    have h := ok k
    rw [e] at h
    exact Option.some.inj h

theorem product_value (a b : Sextic) :
    (product a b).map (value ∘ unpackRow) = some (value a * value b) := by
  obtain ⟨c,r,h⟩ := product_run a b
  rw [r,Option.map_some,Function.comp_apply,h,multiply_value]

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
