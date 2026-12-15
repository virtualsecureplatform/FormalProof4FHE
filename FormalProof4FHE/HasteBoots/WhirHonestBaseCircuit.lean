module
public import FormalProof4FHE.HasteBoots.WhirHonestBaseRows

@[expose] public section
/-! Specialize arithmetic checks to the actual parent. The original
template is the only source of additional slot and row obligations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit
open WhirOtp (Memory)
open WhirAuxFork (Parent)
open WhirPbsAssignment (Assignment pads target gates)
open WhirHonestSeparation (template Conflict)
open WhirRootRegistration (packets)
open WhirPbsTransfer (Separate original)
open WhirHonestBaseRows (Checks Satisfied)
open WhirPbsWord (memory)
open WhirRadixRows (Valid)
open WhirStageReader (check lift)
noncomputable section

variable (v : Assignment) (p : Parent)

def Arithmetic :=
  let pkg := packets v.base.reg p
  Checks (pads v p) pkg.job pkg.space (check _ pkg.left.payload) (check _ pkg.right.payload)
    (lift pkg.left) (lift pkg.right)

structure Template : Prop where
  safe : ∀ i, ¬ Conflict v p i ((template v p).equations i)
  rows : Satisfied (pads v p) (memory (original v p) (pads v p)) (template v p)

theorem linear (empty : ∀ i, ((template v p).equations i).gate = [])
    (rhs : ∀ i, ((template v p).equations i).constant =
      -WhirOtp.eval (pads v p) ((template v p).equations i).aux) :
    Template v p := by
  constructor
  · rintro i ⟨_,e,mem,_⟩
    rw [empty] at mem
    exact List.not_mem_nil mem
  · intro i
    rw [WhirAuxLinear.Equation.value,empty,rhs,neg_add_cancel,zero_add]
    rfl

theorem blank (empty : ∀ i, (template v p).equations i =
    (WhirAuxBuilder.constant (m := v.base.m) 0).row) : Template v p := by
  apply linear
  · intro i
    rw [empty]
    rfl
  · intro i
    rw [empty]
    change (0 : WhirGoldFour.K) = -0
    exact neg_zero.symm

theorem base (t : Template v p) (ok : Arithmetic v p) :
    Valid (original v p) (pads v p) (memory (original v p) (pads v p)) := by
  let pkg := packets v.base.reg p
  exact WhirHonestBaseRows.assembledValid (pads v p) pkg.job pkg.space
    (check _ pkg.left.payload) (check _ pkg.right.payload) (lift pkg.left) (lift pkg.right)
    ok t.rows

theorem separated (t : Template v p) : Separate v p :=
  WhirHonestSeparation.separated v p t.safe

theorem compiled (t : Template v p) (ok : Arithmetic v p) :
    Valid (target v p) (pads v p) (gates v p) ↔ v.claim.output = WhirPbsRelation.result v.claim :=
  WhirPbsTransfer.compiled v p (separated v p t) (base v p t ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit
