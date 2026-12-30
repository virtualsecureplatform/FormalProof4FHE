module
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedTail

@[expose] public section
/-! The contiguous and interleaved full groups and the remaining
scalar iterations together implement a base-by-sextic dot product
on the shorter slice. The size condition is on that slice alone. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
open Tile (Rows row rows iter)

namespace Mixed
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task)

def steps (n : ℕ) := n*56+3

def run : Option Sextic :=
  (Code.evaluate (engine Tile.actual actual) body
    (11+((t.groups*61+5)+steps (t.limit-t.groups*8))) t.args).map Output.unpackRow

theorem last (y : Sextic) (b : Bank Reg) :
    vm.run body ((t.rest t.limit y).start b) 3 = .returned (row y) () := by
  let e := t.rest t.limit y
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 = Code.resume 88 39
      (if t.limit < t.limit then some (.present (.word t.limit),m.write 87 (iter (t.limit+1) t.limit))
        else some (.absent,m)) := rfl
  rw [ite_eq_right (lt_irrefl _)] at h
  rw [show 3 = 1+2 from rfl,Machine.run_add,h]
  rfl

attribute [local irreducible] Machine.run

theorem step (i : ℕ) (y : Sextic) (lt : i < t.limit) :
    Path vm body (t.rest i y) 56
      (t.rest (i+1) (Arithmetic.addRow y (scaled (t.a i) (t.x i)))) := by
  obtain ⟨ha,hx⟩ := lt_min_iff.mp lt
  have h := t.scalar_w i y ha
  exact ((((((((t.start i y lt).trans (t.scalar_x i y hx)).trans (h 0)).trans (h 1)).trans
    (h 2)).trans (h 3)).trans (h 4)).trans (h 5)).trans (t.coordinate_exit i y)

theorem remaining (i : ℕ) (y : Sextic) (le : i ≤ t.limit) (ok : value y = t.upto i) :
    Total vm body (t.rest i y) (steps (t.limit-i))
      (fun v _ => value (Output.unpackRow v) = t.upto t.limit) := by
  rcases le.eq_or_lt with rfl | lt
  · rw [Nat.sub_self]
    exact Code.Total.returned (t.last y) (by rw [Tile.read_row,ok])
  · have eq : value (Arithmetic.addRow y (scaled (t.a i) (t.x i))) = t.upto (i+1) := by
      rw [Arithmetic.addRow_value,scaled_value,ok,upto,upto,Finset.sum_range_succ]
      rfl
    exact (remaining (i+1) _ lt eq).after (t.step i y lt) (by unfold steps; omega)
termination_by t.limit-i
decreasing_by omega

theorem run_value (fit : t.limit < 2^34) :
    ∃ y, t.run = some y ∧ value y = t.upto t.limit := by
  obtain ⟨y,run,ok⟩ := t.vector fit
  have le : t.groups*8 ≤ t.limit := by unfold groups; omega
  have done := (t.remaining _ y le ok).after run le_rfl
  obtain ⟨v,s,r,h⟩ := done.use t.enter
  refine ⟨_,?_,h⟩
  rw [Task.run,engine_eq,Code.evaluate,Code.eval,Code.invoke_add,r]
  rfl

theorem raw_dot (n m : ℕ) (w : Rows) (x : Scalars) (fit : min n m < 2^34) :
    (Task.mk n m w x).run.map value =
      some (∑ i ∈ Finset.range (min n m), value (w i) * algebraMap Goldilocks K (goldValue (x i))) := by
  obtain ⟨y,r,ok⟩ := (Task.mk n m w x).run_value fit
  rw [r,Option.map_some,ok]
  rfl

end Task

end Mixed

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
