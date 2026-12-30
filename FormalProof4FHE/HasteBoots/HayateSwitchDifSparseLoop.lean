module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSparse
public import FormalProof4FHE.HasteBoots.HayateSwitchDifRead

@[expose] public section
/-! Prove both sparse closures take the same sequence of lane
steps. The cursor's upper bound is the active prefix, which also
bounds the source and destination indices. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

namespace Parallel



namespace Sparse

variable (k : Kind) (q : Job) (i : ℕ)

abbrev Path (k : Kind) := Code.Path (vm k) (body k)

def next := frame k q i 11 [(cursor k+1,.present (.word i))]

theorem advance (lt : i < count k q) : Path k (head k q i) 2 (next k q i) := by
  intro b
  let m := (head k q i).before (vm k) (body k) b 0
  have e : (vm k).run (body k) ((head k q i).start b) 1 =
      Code.resume (cursor k+1) 9 (if i < count k q then
        some (.present (.word i),m.write (cursor k) (.iter (count k q) Cell.word (i+1)))
      else some (.absent,m)) := by
    cases k <;> rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left lt]
  unfold m
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def bound := frame k q i 14 [(18+3*shift k,.word i),(21+3*shift k,.word i)]

theorem check_left (lt : i < q.h) : Path k (next k q i) 1 (bound k q i) := by
  intro b
  let m := (next k q i).before (vm k) (body k) b 0
  have e : (vm k).run (body k) ((next k q i).start b) 1 =
      guard m (i < q.h) 14 := by cases k <;> rfl
  rw [e,guard_ok _ lt]
  unfold m
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def computed := frame k q i 16
  [(18+3*shift k,.word i),(19+3*shift k,base (output k q i))]

theorem multiply (lt : i < q.h) : Path k (bound k q i) 1 (computed k q i) := by
  intro b
  let m := (bound k q i).before (vm k) (body k) b 0
  have e : (vm k).run (body k) ((bound k q i).start b) 1 =
      Code.resume (19+3*shift k) 16 ((fields 448
        [if i < q.h then cells q.l i else .empty,base (q.w^(offset k+i))]).map (·,m)) := by
    cases k <;> rfl
  rw [e,ite_eq_left lt]
  unfold m
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def writing := frame k q i 18
  [(19+3*shift k,base (output k q i)),(26+2*shift k,.word i)]

theorem check_right (lt : i < q.h) : Path k (computed k q i) 1 (writing k q i) := by
  intro b
  let m := (computed k q i).before (vm k) (body k) b 0
  have e : (vm k).run (body k) ((computed k q i).start b) 1 =
      guard m (i < q.h) 18 := by cases k <;> rfl
  rw [e,guard_ok _ lt]
  unfold m
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem commit (lt : i < q.h) : Path k (writing k q i) 2 (head k q (i+1)) := by
  intro b
  have tw : q.w^(offset k+(i+1)) = q.w^(offset k+i)*q.w := by rw [← add_assoc,pow_succ]
  unfold head live
  rw [tw]
  cases k <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩ <;>
    exact overwrite i lt _ _

theorem step (fit : Fits k q) (lt : i < count k q) :
    Path k (head k q i) 7 (head k q (i+1)) := by
  have h := lt.trans_le fit.1
  exact ((((advance k q i lt).trans (check_left k q i h)).trans
    (multiply k q i h)).trans (check_right k q i h)).trans (commit k q i h)

theorem loop (fit : Fits k q) (le : i ≤ count k q) :
    Path k (head k q 0) (i*7) (head k q i) := by
  induction i with
  | zero => intro b; cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (step k q i fit le)

end Sparse

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
