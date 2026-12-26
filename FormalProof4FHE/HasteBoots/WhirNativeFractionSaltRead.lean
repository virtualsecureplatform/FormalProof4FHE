module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPublic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltRead
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

open WhirNativeFractionActivationRead (raw)
open WhirConcreteV13ClassicalDomain (route routed stream)
open WhirNativeFractionSaltOrder (order)
open WhirNativeFractionActivationGame (View)
open WhirNativeFractionActivationGuard (openSlot)
open WhirNativeFractionActivationIssue (issuance)
open WhirHonestNativePublic (Trusted)
open WhirConcreteV13Protocol (Pair Pads)

theorem asked (msg : Input) (off len : ℕ) (k : Input → Schedule n) :
    order fit x free (raw fit msg off len k) =
      order fit x free (k (bytes x.2 msg off len)) := by
  unfold raw
  cases r : route fit msg with
  | none => rfl
  | some a =>
    rw [← routed fit r,← stream fit x a off len]
    rfl

variable (i : Fin n) (k : Reply → Schedule n)

theorem opened (t : Trusted) (a : Pads) (p : Pair) (h : free i) :
    order fit x free (openSlot i t a p k) =
      i :: order fit x (fun j => free j ∧ i ≠ j) (k ((issuance t a p).read (session fit x i))) := by
  simp [openSlot,order,h]

theorem reused (q : View Slot) (h : ¬free i) :
    order fit x free (.reveal i q k) =
      order fit x free (k (q.read (session fit x i))) := by
  simp only [order,ite_eq_right h]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltRead
