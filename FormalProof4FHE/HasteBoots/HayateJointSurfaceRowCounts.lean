module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRegistry

@[expose] public section
/-! The physical row count read from each explicit Rust layout is the one used by the extracted directory resolver. This uses the prepared call before any admissibility theorem. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}

open NativeBatch.Engine
open Library.Deferred
open HayateSwitch.Source (Cell Slice ofList ofList_get)
open Values (row rows)
namespace RowCounts
variable (c : Context p)

def height (ls : Value α) (j : ℕ) := ((ls.get j).get 0).num

theorem read (ls : Fin p.count → HayateDeferredBytes.Layout) (i : Fin p.count) :
    height (α := α) (.fields ((List.ofFn ls).map row)) i.val = (ls i).1.val := by
  simp [height,Value.get,row,Values.word,Value.num,i.isLt]

theorem count (i : Fin p.count) :
    c.info.counts.get i.val = .word (p.layout.rows i) := by
  apply ofList_get (X := Item) Cell.word (List.ofFn p.layout.rows)
  simp [i.isLt]

theorem physical (mode : p.layout.lift = true) (prepared : c.Prepared) (i : Fin p.count) :
    height (rows (α := α) c.u) i.val = p.layout.rows i := by
  have eq := (prepared.lifted mode).2
  have same : (Init.physical c.layout).get i.val = .word (p.layout.rows i) := by
    rw [eq,count]
  rw [Init.physical,Context.layout] at same
  rw [rows]
  cases h : c.u.layouts with
  | none =>
    rw [h] at same
    change (ofList (X := Item) id []).get i.val = _ at same
    simp [ofList] at same
  | some ls =>
    rw [h] at same
    change (Init.array _ (ofList liftRow (List.ofFn ls)).cell).get i.val = _ at same
    rw [Init.array_ofList,ofList_get _ _ (y := ls i) (by simp [i.isLt])] at same
    rw [read]
    exact Cell.word.inj same

theorem supplied {ls : Value α}
    (sent : Values.layouts c.u = .variant 1 [ls]) :
    c.u.explicit = true ∧ rows c.u = ls := by
  unfold Values.layouts at sent
  split at sent
  next h => exact ⟨h,(List.cons.inj (Value.variant.inj sent).2).1⟩
  cases sent

theorem absent (sent : Values.layouts (α := α) c.u = .variant 0 []) :
    c.u.explicit = false := by
  unfold Values.layouts at sent
  split at sent
  · cases sent
  next h => exact Bool.eq_false_iff.mpr h

end RowCounts

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
