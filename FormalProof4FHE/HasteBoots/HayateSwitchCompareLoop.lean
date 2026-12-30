module
public import FormalProof4FHE.HasteBoots.HayateSwitchCompareSteps

@[expose] public section
/-! Prove the exact Boolean returned by the loop. The same
fuel bound works for a complete scan and for an early return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Compare
open NativeFields NativeFieldRepresentation
open HayateGoldSix (K)
open Wire (Sextic value sextic)
open Source.Code (Entry Path Total)

variable (x y : Sextic)

theorem loop (n i : ℕ) (size : i+n = 6) (b : Bank GoldWord) :
    vm.run body ((head x y i).start b) (4*n+2) =
      .returned (.flag (decide (same x y i))) () := by
  induction n generalizing i b with
  | zero =>
    have hi : i = 6 := by omega
    subst i
    have ok : same x y 6 := fun _ le lt => False.elim (by omega)
    rw [decide_eq_true ok]
    rfl
  | succ n ih =>
    have lt : i < 6 := by omega
    rw [show 4*(n+1)+2 = 4 + (4*n+2) by omega,Machine.run_add]
    by_cases eq : agree x y i
    · obtain ⟨c,h⟩ := Entry.restart (match_step x y i lt eq b)
      rw [h,ih _ (by omega)]
      simp only [same_step x y lt,eq,true_and]
    · have ne : ¬same x y i := fun h => eq (h i le_rfl lt)
      rw [mismatch x y i lt eq,Machine.returned,decide_eq_false ne]

def slice (xs : List V) := Code.evaluate vm body 27 xs

theorem slice_eq :
    slice (args x y) = some (.flag (decide (value x = value y))) := by
  obtain ⟨b,h⟩ := Entry.restart (enter x y)
  rw [slice,Code.evaluate,Code.eval,show 27 = 1+(4*6+2) from rfl,Code.invoke_add,h,
    loop _ _ _ _ rfl]
  simp only [value_eq,Option.map_some]

end Compare
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
