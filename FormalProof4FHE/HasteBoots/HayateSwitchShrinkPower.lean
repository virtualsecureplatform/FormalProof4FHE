module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkGeometric

@[expose] public section
/-! Refine the mutable power loop at every lookup and multiplication.
Both the base and extension field operations are explicit. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (q : Work)
variable (i j : ℕ)
attribute [local irreducible] power

theorem take_power (h : i < q.heap.powers) :
    Path (q.powerStart i) 1 (q.powerNext i) := by
  intro b
  let m := (q.powerStart i).before vm Code.fold b 0
  change Code.Entry.has _ (Code.resume 50 24 (if i < q.heap.powers then
    some (.present (pRef i),m.write 49 (.iter q.heap.powers pRef (i+1)))
    else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read_power (h : i < q.heap.powers) :
    Path (q.powerNext i) 2 (q.powerInit i) := by
  intro b
  let m := (q.powerNext i).before vm Code.fold b 1
  have key : m.slots 57 = base (q.x i) := by
    change (if i < q.heap.powers then Cell.pair (base (q.x i)) .empty
      else .empty).field 0 = _
    rw [ite_eq_left h]
    rfl
  change Code.Entry.has _ (Code.resume 56 29 (calls Words.fieldModel Arithmetic.Coeff.spec 153 [m.slots 57,.word q.k] m))
  rw [key]
  change Code.Entry.has _ (Code.resume 56 29 ((power (q.x i) q.k).map (·,m)))
  rw [power_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem power_begin (h : i < q.heap.powers) :
    Path (q.powerStart i) 5 (q.powerAt i 0) := by
  refine ((q.take_power i h).trans (q.read_power i h)).trans (k := 2)
    fun _ => ⟨rfl,(q.initial_scale i).symm,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change base (q.x i^q.k) = base (q.y i 0)
  simp [y]

theorem power_more (h : j < q.d) : Path (q.powerAt i j) 1 (q.powerWeight i j) := by
  intro b
  let m := (q.powerAt i j).before vm Code.fold b 0
  change Code.Entry.has _ (Code.resume 62 35 (if j < q.d then
    some (.present (weight q.z j),m.write 61 (.iter q.d (weight q.z) (j+1)))
    else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def powerAfter :=
  q.powerLoop (q.during i (j+1)) (i+1) 52
    [(55,.subptr owner [3,i,1]),(56,base (q.y i j)),(61,.iter q.d (weight q.z) (j+1))]

theorem multiply_power (h : i < q.heap.powers) :
    Path (q.powerWeight i j) 7 (q.powerAfter i j) := by
  intro b
  let m := (q.powerWeight i j).before vm Code.fold b 6
  let a := (q.during i j).scalePower i (1 + q.z j * algebraMap Goldilocks K (q.y i j - 1))
  change Code.Entry.has _ (Code.resume 67 52 (if owner = owner ∧ i < q.heap.powers then
    some (.empty,{m with state := a}) else none))
  have key : a = q.during i (j+1) := by
    unfold a
    rw [map_sub,map_one]
    exact q.next_scale i j
  rw [ite_eq_left ⟨rfl,h⟩,key]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem power_step (h : i < q.heap.powers) (lt : j < q.d) :
    Path (q.powerAt i j) 10 (q.powerAt i (j+1)) := by
  refine ((q.power_more i j lt).trans (q.multiply_power i j h)).trans (k := 2)
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  exact congrArg base (q.square i j)

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
