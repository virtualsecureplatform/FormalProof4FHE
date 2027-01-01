module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAdapterMethods

@[expose] public section
/-! Classify the admissible rotation and switching commitment counts at the PCS ports. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Call Value)
open HayateLocations (Version)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateFlow (Cursor)
open ByteOracle.Xof.Deferred (Request)
open HayateGeometryLayout renaming native → rowLayout
variable {α S T : Type} {b b' : Bool} {v v' : Version} {k k' n n' : ℕ}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World} {c : Call α} {cur : Cursor}
    {q : Request n} {q' : Request n'} {pf pf' : Vectors.Proof}
    {op : Opening n} {op' : Opening n'} {reg : ArgumentsAt α}
open Notice.Headers (Session)
open HayateGeometry (tables stride)
open HayateLocations (keyCount perGate)
variable {left right : ArgumentsAt α} {h : Session v k} {mid dest origin : Cursor}
    {stop : MachineCode.Erasure.State α T} {xs ys : List Wire.Bytes}

theorem rotation_capacity (shape : HayateGeometry.Rotation v k q.plan) : k ≤ 15 := by
  have limit := q.width.isLt
  have size := shape.size.symm.trans q.size
  cases v <;> simp only [HayateLocations.count,perGate] at size <;> omega

/-- For the two rotation formats, the first common positive number of
tables requires at least nineteen gates in each format. -/
theorem rotation_count_unique (positive : 1 ≤ k) (small : k' ≤ 15)
    (same : tables v' k' = tables v k) : v' = v ∧ k' = k := by
  by_cases h : k' ≤ k <;> cases v <;> cases v' <;>
    simp only [tables,stride] at same <;> first | exact ⟨rfl,by omega⟩ | omega

/-- A switch roster can coincide with a rotation roster only for
nineteen gates modulo twenty-six in the prefixed format. -/
theorem switch_count_overlap (same : tables v k = keyCount k') :
    v = .prefixed ∧ 19 ≤ k ∧ (k ≤ 38 → k = 19) := by
  cases v <;> simp only [tables,stride,keyCount] at same
  · omega
  refine ⟨rfl,?_⟩
  by_cases low : 11*k' ≤ 8*k+1
  · omega
  by_cases high : 8*k+3 ≤ 11*k' <;> omega

theorem ArgumentsAt.Opens.root_count (read : reg.Opens obj a w b v' k' op)
    (roots : reg.roots = Values.roots (Roster.order h b')) :
    op.request.plan.count = (Roster.order h b').length := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have points : reg.roots = Values.points op.request.plan :=
    (congrArg ArgumentsAt.roots eq).symm.trans operands.args.roots
  rw [points,Values.points,Values.roots_injective.eq_iff] at roots
  rw [← roots,List.length_ofFn]

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
