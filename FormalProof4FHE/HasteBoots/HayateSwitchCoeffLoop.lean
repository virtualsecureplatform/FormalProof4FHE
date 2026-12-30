module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffSum

@[expose] public section
/-! The six iterations retain the original right operand. On the
left, only earlier coordinates contain the result of the operation. -/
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

namespace Coeff
open Source.Code (Entry Path Total)

variable (minus : Bool) (a b : Sextic)

def prefixRow (i : ℕ) : Sextic := fun d =>
  if d.val < i then mergeRow minus a b d else a d

theorem update_prefix (d : Fin 6) :
    Function.update (prefixRow minus a b d.val) d
        (combine minus (prefixRow minus a b d.val d) (b d)) =
      prefixRow minus a b (d.val+1) := by
  funext j
  by_cases e : j = d
  · subst j
    simp [prefixRow,mergeRow]
  · have ne : j.val ≠ d.val := fun h => e (Fin.ext h)
    rw [Function.update_of_ne e]
    simp only [prefixRow,show (j.val < d.val+1) = (j.val < d.val) from propext (by omega)]

theorem exit : ∀ bank, vm.run (body minus) ((atLane a b 6).start bank) 2 =
    .returned (ext (row a)) () := by
  intro bank
  let m := (atLane a b 6).before vm (body minus) bank 1
  have h : vm.run (body minus) ((atLane a b 6).start bank) 2 =
      .returned (m.slots 0) () := by cases minus <;> rfl
  rw [h]
  congr 1
  cases minus <;> change Cell.data 0 _ = Cell.data 0 _
  all_goals
    congr 1
    funext j
    cases j <;> rfl

attribute [local irreducible] Machine.run

theorem six : Path vm (body minus) (atLane a b 0) 30 (atLane (mergeRow minus a b) b 6) := by
  have step (d : Fin 6) : Path vm (body minus)
      (atLane (prefixRow minus a b d.val) b d.val) 5
      (atLane (prefixRow minus a b (d.val+1)) b (d.val+1)) := by
    rw [← update_prefix]
    exact lane _ _ _ _
  have h := (((((step 0).trans (step 1)).trans (step 2)).trans (step 3)).trans (step 4)).trans
    (step 5)
  change Path vm _ (atLane (prefixRow minus a b 0) b 0) 30 (atLane (prefixRow minus a b 6) b 6) at h
  rw [show prefixRow minus a b 0 = a by funext d; simp [prefixRow],
    show prefixRow minus a b 6 = mergeRow minus a b by funext d; simp [prefixRow,d.isLt]] at h
  exact h

theorem sum_run : sum minus (both a b) = some (ext (row (mergeRow minus a b))) := by
  obtain ⟨bank,h⟩ := Code.Entry.restart (enter minus a b)
  obtain ⟨last,e⟩ := Code.Entry.restart (six minus a b bank)
  rw [sum,Code.evaluate,Code.eval,Code.invoke_add,h,show 32 = 30+2 from rfl,
    Machine.run_add,e,exit]
  rfl

theorem sum_value : (sum minus (both a b)).map result =
    some (if minus then value a - value b else value a + value b) := by
  rw [sum_run,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,merge_value]

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
