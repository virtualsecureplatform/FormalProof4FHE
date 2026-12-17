module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDispatch

@[expose] public section
/-! Bind the statement decoded from the issued header to the filled request.
Profile and sampling fuel are preserved by the concrete collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeAdmission
open InputIndexedOracle NativeTranscript
open WhirHonestNativeDispatch (send parentHeader)
open WhirHonestNativePublic (Trusted message verifier envelope)
open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativeResult (Roots binding header)
open WhirHonestNativeContext (gap)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestStreamProfile (profile)
open WhirHonestStreamDesign (Request)
open WhirHonestDecoderClaim (claim)
open WhirHonestDecoderPublic (bound)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
open WhirPbsRows (Ciphertext)
noncomputable section

private theorem preserved_for {S R : Type} {q g : ℕ}
    (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (u : WhirFixedAssignment.Fixed) (w : World) (j : WhirHonestQuerySchedule.Job u) :
    let c := WhirFixedAssignment.compiled (WhirHonestQuerySelector.installed aux l u w j)
    profile c = profile u.base ∧ c.fuel = u.base.fuel := by
  unfold profile
  exact ⟨rfl,rfl⟩

theorem preserved (r : Request) (ok : r.table.ready = true) (w : World) :
    profile (caseAt r ok w) = profile r.table.design.c ∧
    (caseAt r ok w).fuel = r.table.design.c.fuel := by
  exact preserved_for r.advice.aux r.layout
    (WhirHonestQueryInputs.fixed (WhirHonestCompleteCollect.base r ok)) w
    (WhirHonestCompleteCollect.chosen r ok w)

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
    (roots : Roots) (cursor : Fin 32265) (g : Wire v.c.k)
local notation "P" => verifier t v.c x y v.aux
local notation "T" => message t v.c x y v.aux
local notation "U" => send t x y v roots cursor g

theorem statement : claim (P).params T = (U).table.design.claim := rfl

theorem same (w : World) :
    profile (caseAt U (ready t x y v) w) = profile (P).base ∧
      (caseAt U (ready t x y v) w).fuel = (P).base.fuel :=
  preserved U (ready t x y v) w

theorem encoded (z : Parent)
    (eq : z.prior = (parentHeader t x y v roots cursor).prior) : bound P z T :=
  WhirHonestCompleteBinding.binds P T (envelope t v.c x y v.aux (binding t x y roots))
    (header gap cursor) z eq

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeAdmission
