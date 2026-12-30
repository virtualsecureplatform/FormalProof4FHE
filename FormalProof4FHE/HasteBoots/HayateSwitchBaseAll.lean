module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseZip

@[expose] public section
/-! Every length of dot_base reaches the same field sum. The
fallback does not rely on the accumulator bound. The zero-length
and unequal-length cases use the same Rust control flow. -/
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
variable (t : Task)

def zipFuel (n : ℕ) := 5*n+3

def extension := (Code.evaluate wrapper wrapperBody (2+(7+zipFuel t.len)) t.wrapped).map Arithmetic.result

theorem exit_zip (a : Sextic) (ok : value a = t.upto t.len) :
    Total wrapper wrapperBody (t.loop t.len a) (zipFuel 0) (fun v _ => Arithmetic.result v = t.total) := by
  apply Code.Total.returned _ (v := ext (row a)) (s := ()) _
  · intro b
    let e := t.loop t.len a
    let m := e.before wrapper wrapperBody b 0
    have h : wrapper.run wrapperBody (e.start b) 1 = Code.resume 19 19
        (if t.len < t.len then some (.present (t.pair t.len),m.write 18 (t.iter (t.len+1)))
         else some (.absent,m)) := by rfl
    rw [ite_eq_right (lt_irrefl t.len)] at h
    rw [show zipFuel 0 = 1+2 from rfl,Machine.run_add,h]
    rfl
  · change value (unpackRow (row a)) = _
    rw [Dot.read_row,ok]
    rfl

theorem shortcut (y : Sextic) (get : ℕ → V) (out : get 0 = row y) (ok : value y = t.total) :
    Total wrapper wrapperBody (t.checked (.data 1 get)) 2 (fun v _ => Arithmetic.result v = t.total) := by
  intro b
  let m := (t.checked (.data 1 get)).before wrapper wrapperBody b 1
  refine ⟨m.slots 0,(),rfl,?_⟩
  change value (unpackRow (get 0)) = _
  rw [out,Dot.read_row,ok]

attribute [local irreducible] Machine.run

theorem zip_all (i : ℕ) (a : Sextic) (le : i ≤ t.len) (ok : value a = t.upto i) :
    Total wrapper wrapperBody (t.loop i a) (zipFuel (t.len-i)) (fun v _ => Arithmetic.result v = t.total) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Nat.sub_self]
    exact t.exit_zip a ok
  · have step : value (t.updatedSum i a) = t.upto (i+1) := by
      rw [updated_value,ok,upto,upto,Finset.sum_range_succ]
    exact (zip_all (i+1) _ lt step).after (t.zip_step i a lt) (by unfold zipFuel; omega)
termination_by t.len-i
decreasing_by omega

theorem wrapper_run :
    ∃ v, Code.invoke wrapper wrapperBody (2+(7+zipFuel t.len)) t.wrapped () =
      .returned v () ∧ Arithmetic.result v = t.total := by
  rw [Code.invoke_add]
  by_cases fit : t.len < 2^30
  · obtain ⟨y,get,h,out,ok⟩ := t.select_run fit
    have fast := (t.shortcut y get out ok).weaken (show 2 ≤ 7+zipFuel t.len by omega)
    obtain ⟨v,_,r,e⟩ := fast.use (t.check_run h)
    exact ⟨v,r,e⟩
  · obtain ⟨get,h⟩ := t.decline (le_of_not_gt fit)
    have z : value (Coeff.lift 0) = t.upto 0 := by
      rw [Coeff.lift_value,show goldValue 0 = 0 by rfl,map_zero,upto,
        Finset.range_zero,Finset.sum_empty]
    have tail := t.zip_all 0 _ (Nat.zero_le _) z
    rw [Nat.sub_zero] at tail
    obtain ⟨v,_,r,e⟩ := (tail.after (t.begin_zip get) le_rfl).use (t.check_run h)
    exact ⟨v,r,e⟩

theorem extension_value : t.extension = some t.total := by
  obtain ⟨v,r,ok⟩ := t.wrapper_run
  rw [extension,Code.evaluate,Code.eval,r]
  exact congrArg some ok

theorem raw_dot (n m : ℕ) (a : Dot.Rows) (x : ℕ → GoldWord) :
    (Task.mk n m a x).extension =
      some (∑ i ∈ Finset.range (min n m), value (a i) * algebraMap Goldilocks K (goldValue (x i))) :=
  (Task.mk n m a x).extension_value

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
