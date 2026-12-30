module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkCalls

@[expose] public section
/-! Loop invariants for the geometric terms. Each consumed bit
multiplies the scale by one affine factor and squares the base. -/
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

def y := (q.x i ^ q.k) ^ (2^j)
def multiplier := 1 + q.z j * (algebraMap Goldilocks K (q.y i j) - 1)
def scaled := q.heap.scale i * ∏ t ∈ range j, q.multiplier i t

def donePowers : Heap :=
  {q.heap with scale := fun l =>
    if l < i then q.scaled l q.d else q.heap.scale l}

def during : Heap :=
  {q.heap with scale := Function.update (q.donePowers i).scale i (q.scaled i j)}

theorem initial_scale : q.during i 0 = q.donePowers i := by
  dsimp only [during,donePowers]
  congr 1
  funext l
  by_cases h : l = i
  · subst l
    simp [scaled]
  · simp [Function.update_of_ne h]

theorem next_scale :
    (q.during i j).scalePower i (q.multiplier i j) = q.during i (j+1) := by
  simp [during,Heap.scalePower,scaled,prod_range_succ,mul_assoc]

theorem final_scale : q.during i q.d = q.donePowers (i+1) := by
  dsimp only [during,donePowers]
  congr 1
  funext l
  by_cases h : l = i
  · subst l
    simp
  · simp [Function.update_of_ne h,show l < i+1 ↔ l < i by omega]

theorem square : q.y i j * q.y i j = q.y i (j+1) := by
  rw [y,y,pow_succ, pow_mul,pow_two]

def powerStart := q.powerLoop (q.donePowers i) i

def powerNext := q.powerLoop (q.donePowers i) (i+1) 24 [(50,.present (pRef i))]

def powerInit := q.powerLoop (q.donePowers i) (i+1) 29
  [(55,.subptr owner [3,i,1]),(56,base (q.x i^q.k))]

def powerAt (pc : ℕ := 33) (extra : Live Data := []) :=
  q.powerLoop (q.during i j) (i+1) pc
    ([(55,.subptr owner [3,i,1]),(56,base (q.y i j)),(61,.iter q.d (weight q.z) j)] ++ extra)

def powerWeight := q.powerLoop (q.during i j) (i+1) 35
  [(55,.subptr owner [3,i,1]),(56,base (q.y i j)),
    (61,.iter q.d (weight q.z) (j+1)),(62,.present (ext (q.z j)))]

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
