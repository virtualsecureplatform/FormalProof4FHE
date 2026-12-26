module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTerminal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxStage

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirAuxBuilder (Linear Patch)
open WhirMultiplicity (circuit Lookup)
noncomputable section

variable {n m k : ℕ} {br ks : Setup} (a : Memory) (z : K)

open WhirNativeFractionAuxSplit (term total two blankTerm)
open WhirNativeFractionAuxGkr (headerForm)
open WhirNativeFractionAuxTerminal (terminals lifts Hollow)
open WhirTerminalMachine (Job)
open WhirStageAllocation (Mask Space leftSlot rightSlot build patch row)
open WhirLiftSource (Lift)
open WhirPbsPlacement (assembled)
open scoped Classical

variable (j : Job br ks n m k) (s : Space j) (l r : Mask)
    (u : Lift j.layout.plan.left j.layout.left.data)
    (v : Lift j.layout.plan.right j.layout.right.data)

def EmptyThrough : Prop := ∀ i, i ≤ rightSlot j s → (j.layout.plan.template.equations i).aux = []

def masks := term a z (leftSlot j s) l.ts + term a z (rightSlot j s) r.ts

theorem maskTerms (h : EmptyThrough j s) :
    total a z (patch j s l r).layout.plan.template =
      masks a z j s l r + total a z j.layout.plan.template := by
  have lt := WhirStageAllocation.separate j s
  let f := fun i => term a z i (row j s l r i).row.aux
  let g := fun i => term a z i (j.layout.plan.template.equations i).aux
  have eq : f (leftSlot j s) + f (rightSlot j s) = masks a z j s l r := by
    unfold f row
    rw [ite_eq_left rfl,ite_eq_right lt.ne',ite_eq_left rfl]
    simp only [Mask.linear, WhirLedgerPads.decode, WhirAuxLinear.otp, term, masks,
      WhirLedgerPads.drop_zero]
  refine (two _ _ lt.ne f g ?_ ?_ ?_).trans
    (congrArg (· + total a z j.layout.plan.template) eq)
  · unfold g
    rw [h _ lt.le,blankTerm]
  · unfold g
    rw [h _ le_rfl,blankTerm]
  · intro i hl hr
    unfold f row
    rw [ite_eq_right hl,ite_eq_right hr]

theorem hollow (h : EmptyThrough j s) : Hollow (build j s l r u v) := by
  intro i busy
  have hl : i ≠ leftSlot j s := by
    rintro rfl
    exact busy (.inl ⟨s.leftStart.trans_le (Nat.le_add_right _ _),s.leftEnd⟩)
  have hr : j.layout.plan.right.stage.mult.val < (rightSlot j s).val :=
    s.rightStart.trans_le (Nat.le_add_right _ _)
  have before : i < rightSlot j s :=
    lt_of_not_ge fun hi => busy (.inr (hr.trans_le hi))
  change ((patch j s l r).layout.plan.template.equations i).aux = _
  rw [WhirStageAllocation.untouched _ _ _ _ _ hl before.ne]
  exact h _ before.le

theorem fresh (h : EmptyThrough j s) :
    ∀ i, ((build j s l r u v).job.layout.plan.template.equations
      ((build j s l r u v).pos i)).aux = [] := by
  have off (i : Fin n) (hl : i ≠ leftSlot j s) (hr : i < rightSlot j s) :
      ((patch j s l r).layout.plan.template.equations i).aux = [] := by
    rw [WhirStageAllocation.untouched _ _ _ _ _ hl hr.ne]
    exact h i hr.le
  rintro (i|i)
  · have hi := WhirStageAllocation.beforeLeft j s i
    exact off _ hi.ne (hi.trans (WhirStageAllocation.separate j s))
  · exact off _ (WhirStageAllocation.between j s i).ne' (WhirStageAllocation.beforeRight j s i)

def checks : K :=
  headerForm a z j.layout.plan + (terminals a z j.layout +
    (lifts a z (build j s l r u v) + masks a z j s l r))

theorem applied (h : EmptyThrough j s) :
    total a z (assembled j s l r u v) =
      checks a z j s l r u v + total a z j.layout.plan.template := by
  have eq := WhirNativeFractionAuxTerminal.split a z (build j s l r u v)
    (hollow j s l r u v h) (fresh j s l r u v h)
  change total a z (assembled j s l r u v) =
    headerForm a z j.layout.plan + (terminals a z j.layout +
      (lifts a z (build j s l r u v) + total a z (patch j s l r).layout.plan.template)) at eq
  rw [eq,maskTerms a z j s l r h,checks]
  simp only [add_assoc]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxStage
