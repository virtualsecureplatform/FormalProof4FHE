module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifStageBranch

@[expose] public section
/-! Whole-chunk branches of the staged routine. The concrete
Rayon callbacks are applied to the chunk descriptor and their captures.
Both branches return the same DIF update, with the correct active bound. -/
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
open Parallel (Padded Zeros Limits bulk dense sparse serial tiles)

namespace Top

namespace Round

variable (q : Round) (v : Row)

def sparsePath := q.frame v 45 [(47,.word q.a)]
def sparseJobs := q.frame v 55 [(47,.word q.a),(55,desc q.c q.len)]
def denseJobs := q.frame v 57 [(105,desc q.c q.len)]

theorem group_eq (pos : 0 < q.h) : group q.total q.len = some (desc q.c q.len) := by
  rw [group,ite_eq_right (by unfold len; omega),q.divides pos]

theorem sparse_start (pos : 0 < q.h) :
    Path (q.sparsePath v) 2 (q.sparseJobs v) := by
  intro b
  let m := (q.sparsePath v).before (vm ops) body b 1
  change Code.Entry.has _ (Code.resume 55 55 ((group q.total q.len).map (·,m)))
  rw [q.group_eq pos]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dense_start (pos : 0 < q.h) : Path (q.frame v 47) 2 (q.denseJobs v) := by
  intro b
  let m := (q.frame v 47).before (vm ops) body b 1
  change Code.Entry.has _ (Code.resume 105 57 ((group q.total q.len).map (·,m)))
  rw [q.group_eq pos]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem sparse_step (pos : 0 < q.h) (le : q.a ≤ q.h) (pad : Zeros q.a q.len q.c v) :
    Path (q.sparseJobs v) 2 (q.frame (q.output v) 63) := by
  intro b
  let m := (q.sparseJobs v).before (vm ops) body b 0
  have e : (vm ops).run body ((q.sparseJobs v).start b) 1 =
      Code.resume 54 59 ((if q.len = q.h+q.h then bulk q.len q.c (sparse q.h q.a q.w) v
        else none).map (fun u => (.absent,{m with state := u}))) := rfl
  have ok : bulk q.len q.c (sparse q.h q.a q.w) v = some (q.output v) :=
    Parallel.bulk_sparse pos le _ _ pad
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left (show q.len = q.h+q.h by rfl),ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem dense_step (pos : 0 < q.h) :
    Path (q.denseJobs v) 2 (q.frame (q.output v) 65) := by
  intro b
  let m := (q.denseJobs v).before (vm ops) body b 0
  have e : (vm ops).run body ((q.denseJobs v).start b) 1 =
      Code.resume 104 61 ((if q.len = q.h+q.h then bulk q.len q.c (dense q.h q.w) v
        else none).map (fun u => (.absent,{m with state := u}))) := rfl
  have ok : bulk q.len q.c (dense q.h q.w) v = some (q.output v) :=
    Parallel.bulk_dense _ _ pos _ _
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_left (show q.len = q.h+q.h by rfl),ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advance_sparse (le : q.a ≤ q.h) :
    Path (q.frame (q.output v) 63) 3 (q.final v) := by
  intro b
  rw [final,min_eq_left le,pow_two]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advance_dense (le : q.h ≤ q.a) :
    Path (q.frame (q.output v) 65) 3 (q.final v) := by
  intro b
  rw [final,min_eq_right le,pow_two]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] Machine.run

theorem many (lt : q.e < q.t) (large : 64 ≤ q.h) (many : 4 ≤ q.c)
    (pad : Zeros q.a q.len q.c v) : Path (q.initial v) 13 (q.final v) := by
  have pos : 0 < q.h := by omega
  have e := q.branch v lt large
  by_cases sparse : q.a ≤ q.h
  · rw [decide_eq_true sparse] at e
    have d := q.low_branch v pos
    rw [low,decide_eq_true many] at d
    exact ((((e.trans d).trans (q.sparse_start v pos)).trans (q.sparse_step v pos sparse pad)).trans
      (q.advance_sparse v sparse))
  rw [decide_eq_false sparse] at e
  exact ((((e.trans (q.dense_branch v pos many)).trans (q.dense_start v pos)).trans
    (q.dense_step v pos)).trans (q.advance_dense v (by omega)))

end Round

end Top

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
