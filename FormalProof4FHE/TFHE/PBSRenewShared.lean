module
public import FormalProof4FHE.TFHE.PBSRenewGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

abbrev Rear := Suffix → Word
abbrev Pair := Word × Word
abbrev Joint := Rear × Draw × Prefix × Pair

variable (rows : RowLaws stock)
/-- The additional pair supplies a fresh left noise word. Its second word
is unused, allowing the exchange with the first pair to be a bijection. -/
def law : Measure Joint := (uniform Rear).prod ((experiment rows).prod
  ((uniform Prefix).prod ((operand rows).prod (operand rows))))
instance prob : IsProbabilityMeasure (law rows) := by unfold law; infer_instance

def inject (v : Draw) (p : Prefix) (w : Pair) : Draw :=
  (splitMasks.symm (p,(splitMasks v.1).2),v.2.1,w)

def frontShift (y : Gate.Mask stock) : Equiv.Perm Prefix :=
  Equiv.piCongrRight fun i => addWord (y.front i)
def rearShift (y : Gate.Mask stock) : Equiv.Perm Rear :=
  Equiv.piCongrRight fun i => addWord (y.rest i)

variable (Y : Draw → Gate.Mask stock)

/-- Translate the second mask by the feedback mask, then exchange
the two fresh inputs. All evaluation rows stay in place. -/
def shuffle : Equiv.Perm Joint where
  toFun u :=
    (rearShift (Y u.2.1) u.1, inject u.2.1 (frontShift (Y u.2.1) u.2.2.1) u.2.2.2,
      (splitMasks u.2.1.1).1,u.2.1.2.2)
  invFun u :=
    let v := inject u.2.1 u.2.2.1 u.2.2.2
    ((rearShift (Y v)).symm u.1,v,(frontShift (Y v)).symm (splitMasks u.2.1.1).1,u.2.1.2.2)
  left_inv u := by simp [inject]
  right_inv u := by simp [inject]

theorem point (u : Joint) :
    law rows {u} = (Fintype.card Rear : ENNReal)⁻¹ *
      (((Fintype.card Masks : ENNReal)⁻¹ * ((Measure.pi (rowLaw rows)) {u.2.1.2.1} *
      ((operand rows).prod (operand rows)) {u.2.1.2.2})) *
      ((Fintype.card Prefix : ENNReal)⁻¹ * ((operand rows).prod (operand rows)) {u.2.2.2})) := by
  rcases u with ⟨r,⟨m,z,w⟩,p,h⟩
  simp only [law,experiment,samples,← Set.singleton_prod_singleton,Measure.prod_prod,uniform_singleton]

theorem invariant : HasLaw (shuffle Y) (law rows) (law rows) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  intro u
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (shuffle Y) ⁻¹' {u} = {(shuffle Y).symm u} by ext w; exact (shuffle Y).eq_symm_apply.symm,point,point]
  simp only [shuffle,Equiv.coe_fn_symm_mk,inject]
  exact (show ∀ a b c d e f : ENNReal, a * ((b * (c * d)) * (e * f)) = a * ((b * (c * f)) * (e * d)) from by intros; ac_rfl) _ _ _ _ _ _

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (y : Gate.Mask stock)
def setupRear (r : Rear) : Setup stock := {s with suffixMask := fun i => (r i).val}
def zero : Gate.Mask stock := ⟨fun _ => 0,fun _ => 0⟩

theorem component (h : g.form.right = g.form.left) (w : Word) (z : ℤ) :
    g.component w.val z = g.component (addWord z w).val 0 := by
  simp only [Gate.component,h,mul_zero,add_zero,← mul_add]
  exact ((addWord_mod z w).mul_left _).symm

theorem translate (h : g.form.right = g.form.left) (u : Joint) :
    drawSetup g (setupRear s u.1) (Y u.2.1) (inject u.2.1 u.2.2.1 u.2.2.2).1 =
      drawSetup g (setupRear s (shuffle Y u).1) zero (shuffle Y u).2.1.1 := by
  simp only [shuffle,Equiv.coe_fn_mk,drawSetup,inject,Equiv.apply_symm_apply]
  have hm : g.merge (leftMask (setupRear s u.1) u.2.2.1) (Y u.2.1) =
      g.merge (leftMask (setupRear s (rearShift (Y u.2.1) u.1))
        (frontShift (Y u.2.1) u.2.2.1)) zero := by
    unfold Gate.merge
    congr 1 <;> funext i <;> exact component g h _ _
  unfold combined
  rw [hm]
  rfl
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
