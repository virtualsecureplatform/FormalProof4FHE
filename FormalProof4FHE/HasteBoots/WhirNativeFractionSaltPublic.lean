module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltLaw

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPublic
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

open WhirConcreteV13ClassicalVisible (key)
open WhirConcreteV13Key (Coins)
open WhirConcreteV13Setup (keyRoots trusted)
open WhirMultiDomains (tapes)
open WhirHonestNativePublic (Trusted)
open WhirNativeFractionSaltVisible (forArray)
open WhirNativeFractionSaltUniform (shuffle)
open WhirNativeFractionSaltShuffle (reorder sequence streamEq)
open WhirNativeFractionSaltLaw (preserves)

variable (a : Coins) (tree : Trusted → Schedule n)

def permutation (w : World) := reorder fit (tree (key a w)) w

theorem observed (b : Fin n → Salt) :
    Seen (fun w => permutation fit a tree w b) := by
  have roots : Seen (fun w => keyRoots a (tapes w).1) :=
    fun r => WhirMultiDomains.shared.measurable.fst (WhirConcreteV13Setup.visible a r)
  exact WhirMultiObserve.bind roots
    (g := fun r w => reorder fit (tree (trusted a r)) w b)
    (fun r => forArray fit (tree (trusted a r)) b)

def sequential := shuffle (permutation fit a tree) (observed fit a tree)

theorem preserved :
    MeasurePreserving (sequential fit a tree) (experiment n) (experiment n) :=
  preserves _ _

theorem ordered : List.ofFn (sequential fit a tree x).1 = sequence fit x (tree (key a x.2)) :=
  streamEq fit (tree (key a x.2)) x.2 x.1

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPublic
