module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeCertificate
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAdmission

@[expose] public section
/-! One public decoder for all sampled v13 assignments. On every successful
sample it reads the arithmetic selected by the request with the proof filled in. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeBoundPlan
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted verifier message envelope)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativeResult (Roots binding header)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeFrames (gap)
open WhirHonestNativeRecord (issue)
open WhirHonestNativeCertificate (decode filled mult)
open WhirHonestNativeDecoder (parse)
open WhirHonestCompleteBinding (attachHeader)
open WhirHonestCompleteCollect (sampled)
open WhirHonestNativeSelection (forRequest)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestStreamProfile (profile)
open WhirHonestAdaptivePlan (value)
open WhirHonestDecoderCase (specialize)
open WhirHonestCompiled (spec)
open WhirFixedAssignment (compiled)
open WhirPbsAssignment (request)
open WhirPbsRows (Ciphertext)
open WhirAuxFork (Parent key)
open WhirForkVerifier (Wire)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
local notation "P" => verifier t v.c x y v.aux
local notation "T" => message t v.c x y v.aux
local notation "R" => setup t x y v
local notation "ok" => ready t x y v

def decoder := parse P (decode R ok)

theorem checked {X : Type} (q : OracleProgram.Program X)
    (route : X → WhirHonestStreamDesign.Request) :
    law (WhirHonestParentChecked.forged (profile v.c) (decoder t x y v) 9 q route) ≤ 1 / 2^80 := by
  have h := WhirHonestNativeDecoder.sound P (decode R ok) q route
    (v.budget.le.trans (by decide))
  change law (WhirHonestParentChecked.forged (profile v.c) (decoder t x y v) v.c.fuel q route) ≤ _ at h
  rwa [v.fuel] at h

theorem bindingOfAccepted (r : WhirHonestStreamDesign.Request) (w : World)
    (accepted : WhirHonestParentChecked.accepted (profile v.c) (decoder t x y v) 9 r w) :
    ∃ z f msg, value (WhirHonestParentChecked.initial (profile v.c) 9 r) w = some (z,f) ∧
      WhirHonestDecoderPublic.bound P z msg ∧
      r.table.design.claim = WhirHonestDecoderClaim.claim (P).params msg := by
  obtain ⟨z,f,e,hz,he,hc,_⟩ :=
    WhirHonestParentChecked.decodeAccepted _ _ _ _ _ accepted
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b,msg,hb,good,eq⟩ := WhirHonestNativeDecoder.origin P (decode R ok) _ _ ha
  cases WhirAuxFork.injective v.c.d hb
  split at h
  · cases Option.some.inj h
    exact ⟨_,f,msg,hz,good,hc.symm.trans eq⟩
  · contradiction

variable (roots : Roots) (cursor : Fin 32265) (w : World) (g : Wire v.c.k)
local notation "E" => envelope t v.c x y v.aux (binding t x y roots)
def recordHeader := attachHeader P T E (header (gap (value (issue R ok) w)) cursor)
def send := fill R (recordHeader t x y v roots cursor w) g

local notation "U" => send t x y v roots cursor w g
local notation "A" => forRequest w U ok

set_option maxHeartbeats 950000 in
theorem decoded (hit : sampled R ok w) (z : Parent)
    (prior : z.prior = (recordHeader t x y v roots cursor w).prior) :
    decoder t x y v (key v.c.d z) =
      some (specialize (request (WhirFixedAssignment.assignment A)) z) :=
  WhirHonestNativeDecoder.roundtrip P (decode R ok) T E z (value (issue R ok) w) A prior
    (filled R ok w (recordHeader t x y v roots cursor w) g (settings t x y v).first hit) rfl

theorem matched (z : Parent) :
    (spec (compiled A) z).claims = (spec (caseAt U ok w) z).claims :=
  mult U ok w z

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeBoundPlan
