module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRouting

@[expose] public section
/-! Adaptive four-root passes discharge every preparation condition. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPrelude
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)
open WhirHonestAdaptivePlan (cost)
open WhirHonestNonceScope (Early)
open WhirHonestWireTrees (Good)

variable {X : Type} (s : Checked) (a : Advice) (l : Layout)
    (f : X → Roots → Fields s.design.c.index s.design.c.k) (i : X → Bool)

open WhirHonestStreamPrelude (Plan run)
open WhirHonestStreamFrontRouting (route)

variable {n : ℕ}

theorem early (t : Plan X n) : Early (run t) := by
  induction t with
  | done x => exact WhirHonestNonceScope.blank x
  | more p _ ih =>
    exact WhirHonestNonceScope.chain (WhirHonestNonceRoots.earlyInitial p.layout p.ctx p.initial p.later) ih

theorem clean (t : Plan X n) (w : World) : Good w (run t) := by
  induction t with
  | done x => exact WhirHonestWireTrees.blank w x
  | more p _ ih =>
    exact WhirHonestWireTrees.chain w (WhirHonestWireTrees.earlyInitial w p.layout p.ctx p.initial p.later) ih

theorem commands (t : Plan X n) (w : World) : cost (run t) w ≤ n * 2^18 := by
  induction t with
  | done x => exact Nat.zero_le _
  | @more k p next ih =>
    rw [run,WhirHonestAdaptivePlan.charge,Nat.succ_mul,Nat.add_comm (k * 2^18)]
    exact Nat.add_le_add ((WhirHonestOuterCost.initial p.layout p.ctx p.initial p.later w).le.trans
      (WhirHonestWideDimensions.roots p.layout)) (ih _)

variable (t : Plan X (2^24))

theorem statement : law (loss (program (run t) (route s a l f i))) ≤ 1 / 2^78 :=
  WhirHonestStreamFrontRouting.bounded (run t) s a l f i (early t) (clean t) (commands t)

theorem certificate :
    ∃ e : Set World, law e ≤ 1 / 2^78 ∧ ∀ w ∉ e, ∀ u,
      value (program (run t) (route s a l f i)) w = some u →
      WhirHonestStreamSemantic.certified (compiled u) w := by
  refine ⟨_,statement s a l f i t,?_⟩
  intro w safe u hit
  rw [program,result] at hit
  refine WhirHonestStreamVerdict.certified _ u w hit ?_
  rintro ⟨v,h,bad⟩
  exact safe ⟨v,by rw [program,result]; exact h,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPrelude
