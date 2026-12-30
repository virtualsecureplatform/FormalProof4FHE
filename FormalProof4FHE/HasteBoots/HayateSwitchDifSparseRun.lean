module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSparseLoop

@[expose] public section
/-! Read disjoint outputs of a whole-chunk or tiled sparse
closure. The part beyond the active prefix is preserved exactly. -/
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

variable (k : Kind) (q : Job)

def final := current k q (count k q)

def invoke := Buffers.invoke (sourceMachine (body k) Exponent.power) (body k) (4+(count k q*7+2))
  (args k q) (vec q.h q.l) (vec q.h q.r) ()

def run : Option (Row × Row) := do
  let (_,.vector _ l,.vector _ r,_) ← invoke k q | none
  pure (read l,read r)

theorem enter (fit : Fits k q) :
    (head k q 0).has ((vm k).run (body k) (initial k q) 4) := by
  cases k with
  | whole => exact whole_enter q
  | tile b => exact tile_enter q b fit.2

theorem finish (b : Bank Data) :
    Buffers.both (vm k) (body k)
      ((vm k).run (body k) ((head k q (count k q)).start b) 2) =
        some (.absent,vec q.h q.l,vec q.h (final k q),()) := by
  let i := count k q
  let m := (head k q i).before (vm k) (body k) b 0
  have e : (vm k).run (body k) ((head k q i).start b) 1 =
      Code.resume (cursor k+1) 9 (if i < i then
        some (.present (.word i),m.write (cursor k) (.iter i Cell.word (i+1)))
      else some (.absent,m)) := by
    unfold m i
    cases k <;> rfl
  rw [show (2 : ℕ) = 1+1 from rfl,Machine.run_add,e,ite_eq_right (lt_irrefl i)]
  unfold m i
  cases k <;> rfl

theorem invoke_eq (fit : Fits k q) :
    invoke k q = some (.absent,vec q.h q.l,vec q.h (final k q),()) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (enter k q fit)
  obtain ⟨c,step⟩ := Code.Entry.restart (loop k q _ fit le_rfl b)
  rw [invoke,sourceMachine_eq]
  change Buffers.both (vm k) _ ((vm k).run (body k) (initial k q) (4+(count k q*7+2))) = _
  rw [Machine.run_add,h,Machine.run_add,step,finish]

theorem run_eq (fit : Fits k q) :
    run k q = some (q.l,final k q) := by
  rw [run,invoke_eq k q fit]
  rfl

theorem tile (b : ℕ) (h : b*2048 < 2^64) :
    ∃ r, run (.tile b) q = some (q.l,r) ∧
      ∀ i < q.h, r i = q.l i * q.w^(b*2048+i) := by
  refine ⟨_,run_eq _ q ⟨le_rfl,h⟩,?_⟩
  intro i hi
  change patch q.h _ _ i = _
  rw [patch,ite_eq_left hi]
  rfl

end Sparse

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
