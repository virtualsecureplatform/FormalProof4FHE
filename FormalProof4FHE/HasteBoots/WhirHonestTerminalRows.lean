module
public import FormalProof4FHE.HasteBoots.WhirHonestSeparation

@[expose] public section
/-! Emit zero terminal and lift equations from their unmasked meanings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTerminalRows
open WhirOtp (Memory)
open WhirAuxBuilder (value read_add read_scale read_constant read_total)
open WhirLookupRegistration (Setup)
open WhirPulled (Query lift clear read_pulled read_base read_projected)
open WhirUsedSources (Bank source)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data Test Valid equation folded emitted expected values)
open WhirLiftSource (Lift Rep Target original expand entry)
noncomputable section

variable {n m p h : ℕ} {s : Setup} (a g : Memory)

theorem shared (b : Bank p) (q : Query p h) (ok : WhirUsedSources.Valid b q a)
    (i : WhirUsedSources.Row b) :
    value a g (WhirUsedSources.row (m := m) b q i) = 0 := by
  unfold WhirUsedSources.row
  split
  · rw [read_projected,ok.padding,map_zero]
  · simp only [read_add,read_scale,read_base,neg_one_mul,← sub_eq_add_neg,sub_eq_zero]
    exact congrArg lift (congrFun (ok.equal i.1) _)

variable (c : Chain s n m) (d : Data s)

theorem terminal (ok : Valid c d a) (t : Test d) :
    value a g (equation c d t) = 0 := by
  rcases t with t|⟨i,j⟩
  · exact shared a g _ _ ok.sources t
  fin_cases j
  · change value a g (WhirGkrTerminal.numerator c d i) = 0
    rw [WhirGkrTerminal.numerator,read_add,folded,read_constant,NativePrefixMask.prefix_eq_evaluate,
      ok.num]
    exact add_neg_cancel _
  · change value a g (WhirGkrTerminal.denominator c d i) = 0
    simp only [WhirGkrTerminal.denominator,read_add,folded,read_constant,read_scale,emitted,
      read_pulled,neg_one_mul]
    have h := ok.den i
    unfold expected values at h
    linear_combination h

variable (z : Lift c d)

def Folded := ∀ i : Rep d, clear (source d.bank i.val) a =
  MatrixFold.foldAll ((original c d).toList.drop z.depth)
    (expand ((original c d).toList.drop z.depth) (z.layout i) (fun j => clear (entry (z.rows i) j) a))

theorem lifted (ok : Folded a c d z) (t : Target d) :
    value a g (WhirLiftSource.equation c d z t) = 0 := by
  obtain ⟨i,j⟩ := t
  have h := congrFun (ok i) j
  rw [WhirLiftSource.merged] at h
  simp only [WhirLiftSource.equation,WhirLiftSource.check,read_add,read_scale,read_total,
    read_base,neg_one_mul,← sub_eq_add_neg,sub_eq_zero,h,Finset.sum_apply,Matrix.mulVec,
    dotProduct,map_sum,map_mul]

theorem mask (x : WhirStageAllocation.Mask) (rhs : x.rhs = WhirOtp.eval a x.ts) :
    value a g (x.linear (m := m)) = 0 := by
  apply (WhirLedgerPads.registered a g x.ts x.rhs).mpr
  apply (WhirOtp.recorded a x.ts x.rhs).mp
  simp only [WhirOtp.residual,LinearEquiv.symm_apply_apply,neg_add_eq_zero]
  exact rhs

end
end FormalProof4FHE.HasteBoots.WhirHonestTerminalRows
