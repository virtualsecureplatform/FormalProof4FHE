module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
import all Init.Data.String.Defs

@[expose] public section
/-! Only scalar challenge keys of the selected profile need to remain unread. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarScope
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestScalarFrame (later)
open WhirSharedSumcheck (alphaTag gammaTag)
open WhirHonestNonceScope (Guarded)
open WhirMerkleCache (keys)
open WhirLifetimeSearch (path)
open OracleProgram (Program)
noncomputable section

def Clear (pr : Digest) (x : Input) := ∀ (tag pre : Input), pre.head? = some 0 → later tag →
  WhirRowSearch.streamKey pr tag pre ≠ x

variable {X : Type} {p : Program X} {pr : Digest}

def Fresh (p : Program X) (pr : Digest) :=
  ∀ w x, x ∈ keys (path p w) → Clear pr x

theorem guarded (ok : Guarded p) : Fresh p pr := by
  intro w x h tag pre head label eq
  subst x
  exact WhirHonestNonceScope.laterFresh ok w pr tag pre head label h

theorem laterFresh (ok : Fresh p pr) (w : World) (tag pre : Input) (head : pre.head? = some 0)
    (label : later tag) : WhirRowSearch.streamKey pr tag pre ∉ keys (path p w) :=
  fun h => ok w _ h tag pre head label rfl

theorem scalarFresh (ok : Fresh p pr) (w : World) (tag pre : Input) (head : pre.head? = some 0)
    (label : tag = alphaTag ∨ tag = gammaTag) :
    WhirRowSearch.streamKey pr tag pre ∉ keys (path p w) := by
  apply laterFresh ok w tag pre head
  rcases label with rfl | rfl <;> unfold later WhirHonestScalarFrame.other <;> decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarScope
