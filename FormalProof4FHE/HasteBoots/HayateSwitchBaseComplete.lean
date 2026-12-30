module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseRows

@[expose] public section
/-! Terminate the row loop on the remaining number of input pairs.
An explicit budget handles either stride, including empty inputs and
all three possible remainders. -/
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

namespace BaseDot
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task) (i : ℕ) (s : State)

def Correct := ∀ d, Exact (s d) (t.prefixSum i d)

theorem correct_zero : t.Correct 0 zeros := by
  intro d
  simpa only [prefixSum,zeros,Finset.range_zero,Finset.sum_empty] using empty_exact

theorem exit :
    Total rowVM rowBody (t.outer t.len s) (fuel 0) (fun v _ => v = stack s) := by
  apply Code.Total.returned _ (s := ()) rfl
  intro b
  let e := t.outer t.len s
  let m := e.before rowVM rowBody b 0
  have h : rowVM.run rowBody (e.start b) 1 =
      .atBlock (if decide (t.len < t.len) then 2 else 3) m := rfl
  rw [decide_eq_false (lt_irrefl t.len)] at h
  rw [show fuel 0 = 1+1 from rfl,Machine.run_add,h]
  rfl

attribute [local irreducible] Machine.run

theorem all (i : ℕ) (s : State) (ok : t.Correct i s) (le : i ≤ t.len) (fit : t.len < 2^30) :
    Total rowVM rowBody (t.outer i s) (fuel (t.len-i))
      (fun v _ => ∃ u, v = stack u ∧ t.Correct t.len u) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Nat.sub_self]
    intro b
    obtain ⟨v,r,h,w⟩ := t.exit s b
    exact ⟨v,r,h,s,w,ok⟩
  · have h := t.progress i lt
    have next : t.Correct (i+t.stride i) (t.next i s) :=
      fun d => t.advance_exact i d _ (ok d) lt fit
    exact (all _ _ next h.2 fit).after (t.iteration i s lt fit) (by unfold fuel; omega)
termination_by t.len-i
decreasing_by have := t.progress i lt; omega

theorem rows_run (fit : t.len < 2^30) :
    ∃ u, rows t.weights t.scalars t.len = some (stack u) ∧ t.Correct t.len u := by
  obtain ⟨_,_,r,u,rfl,ok⟩ := (t.all 0 zeros t.correct_zero (Nat.zero_le _) fit).use t.enter_rows
  refine ⟨u,?_,ok⟩
  rw [Nat.sub_zero,rowArgs] at r
  rw [rows,Code.evaluate,Code.eval,Code.invoke_add,r]
  rfl

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
