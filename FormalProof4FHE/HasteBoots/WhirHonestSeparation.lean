module
public import FormalProof4FHE.HasteBoots.WhirHonestPrefixRows

@[expose] public section
/-! Separate the reserved PBS suffix from all generated verifier rows.
Only the original template can introduce a conflicting gate read. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSeparation
open WhirPbsAssignment (Assignment block index)
open WhirPbsTransfer (Separate original Blank)
open WhirStageReader (check lift)
open WhirStageWeights (Fits)
open WhirAuxFork (Parent)
open WhirRootRegistration (packets root)
open WhirPbsPlacement (gateEnd)
open WhirHonestPrefixRows (Covered covered)
noncomputable section

variable (v : Assignment) (a : Parent)

def template := (packets v.base.reg a).job.layout.plan.template
def bound := gateEnd (packets v.base.reg a).job

theorem inherited (i : Fin v.base.n) :
    Covered (bound v a) ((template v a).equations i) ((original v a).equations i) := by
  let p := packets v.base.reg a
  exact covered p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right) i

def Conflict (i : Fin v.base.n) (row : WhirAuxLinear.Equation) :=
  (¬ ∃ t, index v a t = i) ∧
  ∃ e ∈ row.gate, ∃ p ∈ (block v a).mul, e.1 / 4 = p.idx.val

theorem conflict (i : Fin v.base.n) (h : Conflict v a i ((original v a).equations i)) :
    (original v a).equations i = (template v a).equations i := by
  rcases inherited v a i with small|same
  · obtain ⟨e,mem,p,hp,eq⟩ := h.2
    have low := small e mem
    have high : bound v a ≤ p.idx.val := (v.free (root a)).2 p hp
    omega
  · exact same

theorem separated (safe : ∀ i, ¬ Conflict v a i ((template v a).equations i)) :
    Separate v a := by
  intro i free e mem p hp eq
  have h : Conflict v a i ((original v a).equations i) := ⟨free,e,mem,p,hp,eq⟩
  exact safe i (conflict v a i h ▸ h)

theorem prefixRows (small : ∀ i, Fits (bound v a * 4) ((template v a).equations i).gate) :
    Separate v a := by
  apply WhirPbsTransfer.separated
  intro i _
  rcases inherited v a i with h|h
  · exact h
  · rw [h]
    exact small i

theorem linear (empty : ∀ i, ((template v a).equations i).gate = []) : Separate v a := by
  apply prefixRows
  intro i
  rw [empty]
  exact WhirAuxBuilder.zeroTerms _

theorem reserved (t : Fin (block v a).rows.length) :
    (original v a).equations (index v a t) = (template v a).equations (index v a t) := by
  let p := packets v.base.reg a
  apply WhirPbsPlacement.row p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right)
  change (WhirStageAllocation.rightSlot p.job p.space).val <
    (WhirStageAllocation.rightSlot p.job p.space).val + 1 + t.val
  omega

theorem blank (empty : ∀ t, (template v a).equations (index v a t) =
    (WhirAuxBuilder.constant (m := v.base.m) 0).row) : Blank v a :=
  fun t => (reserved v a t).trans (empty t)

end
end FormalProof4FHE.HasteBoots.WhirHonestSeparation
