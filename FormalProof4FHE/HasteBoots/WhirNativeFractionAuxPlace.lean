module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxStage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxPlace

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

open WhirPbsEmit (Block)
open WhirPbsPlacement (write place reserve pos)
open WhirAuxBuilder (patchedRow)
open WhirNativeFractionPbsCharge (region)
open WhirNativeFractionAuxStage (checks EmptyThrough applied)

variable (b : Block m) (fit : (rightSlot j s).val + 1 + b.rows.length ≤ n)

def Blank : Prop := ∀ i, (j.layout.plan.template.equations i).aux = []

theorem outside (h : Blank j) (i : Fin n) (off : i ∉ Set.range (pos j s b fit)) :
    ((write j s b fit).layout.plan.template.equations i).aux = [] := by
  change (patchedRow (WhirPbsEmit.patch b (pos j s b fit))
    (WhirTopCircuit.base (design j.layout.plan)) i).row.aux = []
  have no : ¬ ∃ t, (WhirPbsEmit.patch b (pos j s b fit)).pos t = i := off
  rw [patchedRow,Function.extend_apply' _ _ _ no]
  exact h i

theorem empty (h : Blank j) :
    EmptyThrough (write j s b fit) (reserve j s b fit) := by
  intro i hi
  apply outside j s b fit h
  rintro ⟨t,rfl⟩
  exact (Nat.lt_add_right _ (Nat.lt_succ_self (rightSlot j s).val)).not_ge hi

theorem publicTerms (h : Blank j) :
    total a z (write j s b fit).layout.plan.template =
      region a z j s b fit (place j s l r u v b fit) := by
  have inj : Function.Injective (pos j s b fit) :=
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  symm
  refine Fintype.sum_of_injective _ inj _ _ ?_ ?_
  · intro i off
    rw [outside j s b fit h i off,blankTerm]
  · intro i
    have later : rightSlot j s < pos j s b fit i := Nat.lt_add_right _ (Nat.lt_succ_self _)
    exact congrArg (fun e => term a z (pos j s b fit i) e.aux)
      (WhirPbsPlacement.row (write j s b fit) (reserve j s b fit) l r u v _ later)

theorem split (h : Blank j) :
    total a z (place j s l r u v b fit) = checks a z j s l r u v +
      region a z j s b fit (place j s l r u v b fit) := by
  have eq := applied a z (write j s b fit) (reserve j s b fit) l r u v (empty j s b fit h)
  rw [publicTerms a z j s l r u v b fit h] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxPlace
