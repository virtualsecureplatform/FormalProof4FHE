module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCensus

@[expose] public section
/-! Recover the row geometry, canonical high-variable layouts and full opening schedule from the returned census and the physical counts consumed by the resolver. -/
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

open ByteOracle.Xof.Deferred (Request load)
open Notice.Headers.Session (geometry)
open Notice.RoleReader (scheduled)
open InputIndexedOracle (World)
open HayateDesign (Setup)

namespace Values
theorem optional_injective : Function.Injective (optional (α := α)) := by
  rintro (_|x) (_|y) h <;> simp [optional,word_injective.eq_iff] at h ⊢
  exact h

theorem row_injective : Function.Injective (row (α := α)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simpa [row,word_injective.eq_iff,(vec_injective optional_injective).eq_iff] using h

theorem height_native (i : ℕ) :
    ((row (α := α) (HayateGeometryLayout.native v k i)).get 0).num = HayateGeometry.height v k i :=
  (HayateGeometryLayout.valid v k i).1

theorem map_native (u : NativeBatch.Input p) (ls : Value α) (eq : rows u = ls)
    (length : ls.len = p.count) (positive : 0 < p.count)
    (slots : ∀ i < p.count, ls.get i = row (HayateGeometryLayout.native v k i)) :
    u.layouts = some (fun i => HayateGeometryLayout.native v k i.val) := by
  subst ls
  unfold rows at length slots
  cases h : u.layouts with
  | none =>
    rw [h] at length
    exact False.elim (positive.ne (show 0 = p.count from length))
  | some ls =>
    rw [h] at slots
    apply congrArg some
    funext i
    apply row_injective (α := α)
    simpa [Value.get,i.isLt] using slots i.val i.isLt

end Values

namespace Census
variable {q : ByteOracle.Xof.Deferred.Request n} {a : Setup} {w : World}
    {pf : Vectors.Proof} {ls : Value α}

theorem shape (h : Census b v k (Values.points q.plan) (Values.stages (q.stages.source pf)) ls)
    (mode : q.plan.layout.lift = b)
    (maps : Values.layouts q.stages = if b then .variant 1 [ls] else .variant 0 [])
    (prepared : (ByteOracle.Xof.Deferred.load q w a pf).Prepared) :
    geometry v k b q ∧
    (b = true → q.stages.layouts = some (fun i => HayateGeometryLayout.native v k i.val)) ∧
    q.stages.explicit = b ∧ Notice.RoleReader.scheduled v k b q pf := by
  have len := h.count
  rw [Values.points_length] at len
  have order := h.order
  rw [Values.registered,Values.points_equal] at order
  have checked : Notice.RoleReader.scheduled v k b q pf := order
  let c := ByteOracle.Xof.Deferred.load q w a pf
  cases b
  · exact ⟨⟨mode,len⟩,by simp,RowCounts.absent c maps,checked⟩
  obtain ⟨explicit,same⟩ := RowCounts.supplied c (ls := ls) maps
  have length := h.length rfl
  have slots := h.slots rfl
  rw [Values.points_length] at length slots
  have count : q.plan.count = HayateGeometry.tables v k := len
  have pos : 0 < q.plan.count := by rw [count,HayateGeometry.tables];omega
  have exactRows := Values.map_native c.u ls same length pos slots
  refine ⟨⟨mode,count,fun i => ?_⟩,fun _ => exactRows,explicit,checked⟩
  rw [← RowCounts.physical (α := α) c mode prepared i,same,RowCounts.height,slots _ i.isLt]
  exact Values.height_native _

end Census

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
