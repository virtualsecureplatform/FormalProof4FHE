module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseComplete
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedInvariant

@[expose] public section
/-! The scalar return closure reduces a pair of carry chains in
each coefficient. The vector return closure copies the six words in
order. Both are instantiated with the extracted FnMut bodies. -/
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

def capture (x : V) : V := .data 0 fun j => if j = 0 then x else .empty

def finishCall (id : ℕ) (xs : List V) :=
  if id = 571 then done xs else none

def entry (f : V) (d : Fin 6) :=
  Code.evaluate (Code.plain finishCall) Code.baseFinishLane 3 [f,.pair (.word d.val) .empty]

def copy (f : V) (d : Fin 6) :=
  Code.evaluate (Code.plain fun _ _ => none) Code.baseViewLane 2 [f,.pair (.word d.val) .empty]

def result (s : State) : Sextic := fun d => output (s d)

theorem lane (s : State) (d : Fin 6) :
    entry (capture (stack s)) d = some (gold (output (s d)).val) := by
  let vm := Code.plain finishCall
  let xs := [capture (stack s),Cell.pair (.word d.val) .empty]
  let m := Code.before vm Code.baseFinishLane 1 xs ()
  have h : Code.invoke vm Code.baseFinishLane 2 xs () =
      Code.resume 0 4 ((done [pack (s d)]).map (·,m)) := by
    fin_cases d <;> rfl
  rw [done_run] at h
  rw [entry,Code.evaluate,Code.eval,Code.invoke_add _ _ 2 1,h]
  rfl

theorem view (a : Sextic) (d : Fin 6) :
    copy (capture (row a)) d = some (gold (a d).val) := by
  fin_cases d <;> rfl

theorem finish_run (s : State) :
    collect (entry (capture (stack s))) = some (row (result s)) := by
  rw [funext (lane s)]
  exact collect_eq (result s)

theorem view_run (a : Sextic) :
    collect (copy (capture (row a))) = some (row a) := by
  rw [funext (view a),collect_eq]

namespace Task
variable (t : Task)

def total := ∑ j ∈ Finset.range t.len, Packed.Mixed.term (t.a j) (t.x j)

theorem result_value (s : State) (ok : t.Correct t.len s) (fit : t.len < 2^30) :
    value (result s) = t.total := by
  apply HayateGoldSix.basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,total,map_sum]
  funext d
  change goldValue (output (s d)) = _
  rw [(ok d).finish (t.sum_lt t.len d fit),prefixSum,Nat.cast_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Packed.Mixed.coord,Nat.cast_mul]
  rfl

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
