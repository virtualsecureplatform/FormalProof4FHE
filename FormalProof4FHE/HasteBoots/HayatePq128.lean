module
public import FormalProof4FHE.HasteBoots.HayateConformance

@[expose] public section
/-!
# Security of the ordinary verifier for both PQ128 layouts

The two bounds concern acceptance with an incorrect statement
and acceptance with no recoverable canonical trace. They use
the original verifier state and its uninstrumented decision.
-/
namespace FormalProof4FHE.HasteBoots.HayatePq128

open HayateByteDomain (D X)
open HayateXofReader (Verifier)
open HayateConformance (Conforms)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateObserved (Packet)
open HayateFull (Integrity)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)
include domain hq cap

theorem protocol16 (u : Batch)
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (ok : Conforms u.limits.2.1 u.size (fused prof u) (switching prof u)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateFullSecurity.protocol16 _ p steps q _ _ domain hq cap prof u
      _ _ _ _ (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem protocol17 (u : Batch)
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (ok : Conforms u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateFullSecurity.protocol17 _ p steps q _ _ domain hq cap prof u
      _ _ _ _ (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem one16
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (ok : Conforms (by decide) (by decide) (single16 prof) (singleKey prof)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateFullSecurity.one16 _ p steps q _ _ domain hq cap prof
      _ _ _ _ (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem one17
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (ok : Conforms (by decide) (by decide) (single17 prof) (singleKey prof)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateFullSecurity.one17 _ p steps q _ _ domain hq cap prof
      _ _ _ _ (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

end
end FormalProof4FHE.HasteBoots.HayatePq128
