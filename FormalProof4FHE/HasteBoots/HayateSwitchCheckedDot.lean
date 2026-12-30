module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedWrapper
public import FormalProof4FHE.HasteBoots.HayateSwitchQuadratic

@[expose] public section
/-! Declaration 25 on finite vectors. Supply equal, checked lengths
and arbitrary representatives. Values outside the slices never enter
the sum. The verifier uses a fixed section of the representation
map, which has the same result as any other representatives. -/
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

open Packed.Tile (Rows Task)
variable {n : ℕ}

def wordsOf (f : Fin n → K) : Rows :=
  fun i => if h : i < n then sextic (f ⟨i,h⟩) else sextic 0

def checkedDot (w x : Fin n → K) : Option K :=
  (Task.mk n n (wordsOf w) (wordsOf x)).extension.map value

theorem represented_dot (fit : n ≤ 2^63) (w x : Fin n → K) (a b : Rows)
    (ha : ∀ i : Fin n, value (a i.val) = w i)
    (hb : ∀ i : Fin n, value (b i.val) = x i) :
    (Task.mk n n a b).extension.map value = some (dot w x) := by
  rw [Task.raw_dot _ _ _ _ (by omega),min_self,← Fin.sum_univ_eq_sum_range,dot]
  simp only [ha,hb]

theorem wordsOf_value (f : Fin n → K) (i : Fin n) :
    value (wordsOf f i.val) = f i := by
  rw [wordsOf,dite_eq_left i.isLt,value_sextic]

theorem checkedDot_eq (fit : n ≤ 2^63) (w x : Fin n → K) :
    checkedDot w x = some (dot w x) :=
  represented_dot fit w x _ _ (wordsOf_value w) (wordsOf_value x)

theorem width_fit {d : ℕ} (small : d < 64) : 2^d ≤ (2:ℕ)^63 :=
  Nat.pow_le_pow_right (by decide) (by omega)

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
