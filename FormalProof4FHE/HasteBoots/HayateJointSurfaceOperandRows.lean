module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCheckedRun

@[expose] public section
/-! Recover the role and layout even when the two readers use different indices. -/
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

/-- Read the native layout solely from the PCS arguments. -/
theorem Operand.layout_value (ok : Operand obj a true v k c cur q pf)
    (i : Fin q.plan.count) :
    ((c.arg 4).get 0).get i.val = Values.row (rowLayout v k i.val) := by
  simp [ok.args.layouts,Values.layouts,ok.explicit,Value.get,Values.rows,ok.slots,i.isLt]

theorem Operand.table_count (left : Operand obj a b v k c cur q pf)
    (right : Operand obj a b' v' k' c cur q' pf') :
    q.plan.count = q'.plan.count := by
  rw [← Values.points_length (α := α) q.plan,← Values.points_length (α := α) q'.plan,
    ← left.args.roots,← right.args.roots]

theorem Operand.mode_eq (left : Operand obj a b v k c cur q pf)
    (right : Operand obj a b' v' k' c cur q' pf') : b = b' := by
  have eq := left.args.scheme.symm.trans right.args.scheme
  rw [left.mode,right.mode] at eq
  cases b <;> cases b' <;> first | rfl | contradiction

theorem layout_agrees {i : ℕ}
    (eq : Values.row (α := α) (rowLayout v k i) = Values.row (rowLayout v' k' i)) :
    HayateGeometry.height v k i = HayateGeometry.height v' k' i ∧
      rowLayout v k i = rowLayout v' k' i := by
  have first := congrArg (fun x => (x.get 0).num) eq
  change (rowLayout v k i).1.val = (rowLayout v' k' i).1.val at first
  have sizes := (HayateGeometryLayout.valid v k i).1.symm.trans
    (first.trans (HayateGeometryLayout.valid v' k' i).1)
  refine ⟨sizes,?_⟩
  unfold HayateGeometry.height at sizes
  unfold rowLayout
  by_cases l : HayateGeometry.duplicated v k i <;>
    by_cases r : HayateGeometry.duplicated v' k' i <;> simp [l,r] at sizes ⊢

theorem Operand.aligned (left : Operand obj a b v k c cur q pf)
    (right : Operand obj a b' v' k' c cur q' pf') :
    Operand obj a b v k c cur q' pf' := by
  cases left.mode_eq right
  refine ⟨right.args,right.parent,right.mode,?_,right.explicit,?_,right.valid,right.used⟩
  · intro i
    rw [right.heights]
    cases b
    · rfl
    have j : i.val < q.plan.count := (left.table_count right).symm ▸ i.isLt
    have eq := (left.layout_value ⟨i.val,j⟩).symm.trans (right.layout_value i)
    exact (layout_agrees eq).1.symm
  · rw [right.slots]
    cases b
    · rfl
    apply congrArg some
    funext i
    have j : i.val < q.plan.count := (left.table_count right).symm ▸ i.isLt
    have eq := (left.layout_value ⟨i.val,j⟩).symm.trans (right.layout_value i)
    exact (layout_agrees eq).2.symm

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
