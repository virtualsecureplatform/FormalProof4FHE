module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOperandRows

@[expose] public section
/-! The recorded operands determine the physical width and accepted result. -/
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

theorem row_width {p : HayateReadRows.Plan n} {r : HayateReadRows.Plan n'}
    (length : p.count = r.count)
    (agree : ∀ i j, i.val = j.val → p.layout.rows i = r.layout.rows j) : n = n' := by
  rw [← p.size,← r.size]
  rcases p with ⟨m,l,_,_⟩
  rcases r with ⟨m',l',_,_⟩
  change m = m' at length
  subst m'
  have eq : l.rows = l'.rows := funext fun i => agree i i rfl
  change (∑ i, l.rows i) = ∑ i, l'.rows i
  rw [eq]

theorem Operand.width_eq (left : Operand obj a b v k c cur q pf)
    (right : Operand obj a b' v' k' c cur q' pf') : n = n' := by
  have same := left.aligned right
  apply row_width (p := q.plan) (r := q'.plan) (left.table_count right)
  intro i j eq
  rw [left.heights,same.heights,eq]

theorem ArgumentsAt.Opens.width_eq (left : reg.Opens obj a w b v k op)
    (right : reg.Opens obj a w b' v' k' op') : n = n' := by
  obtain ⟨c,eq,one⟩ := left.operands
  obtain ⟨d,eq',two⟩ := right.operands
  exact (one.congr (eq.trans eq'.symm)).width_eq two

theorem ArgumentsAt.Opens.agree {other : Opening n} (left : reg.Opens obj a w b v k op)
    (right : reg.Opens obj a w b' v' k' other) : op = other := by
  obtain ⟨c,eq,one⟩ := left.operands
  obtain ⟨d,eq',two⟩ := right.operands
  have one' := one.congr (eq.trans eq'.symm)
  obtain ⟨hq,hp⟩ := one'.unique (one'.aligned two)
  exact Opening.eq_of_inputs hq hp left.accepted right.accepted

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
