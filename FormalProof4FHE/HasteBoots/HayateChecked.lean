module
public import FormalProof4FHE.HasteBoots.HayateCheckedSecurity

@[expose] public section
/-!
# PQ128 integrity with the submitted messages and actual request plan

The driver, final state decoder and both prefix parsers can be
arbitrary. The theorem is about the conjunction of the driver's
decision and the local checks. It does not assert that a specific
external verifier always satisfies these checks.
-/
namespace FormalProof4FHE.HasteBoots.HayateChecked

open InputIndexedOracle (Input World)
open HayateProfiles (Tape)
open HayateByteDomain (D left)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage mainBill keyBill)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateParcel (Parcel)
open HayatePublication (Policy valid Index)
open HayateHistory (Page read)
open HayateSubmissions (Fields)
open HayatePublicMessages (Contents Decoder sent policy scheme)
open HayateDrawPlan (Draw Entry requests)
open HayateDrawCharges (charges)
open HayateTypedInput (matchesDraw)
open HayateExecution (bill)
open HayateOnce (Proof)
open HayateObserved (Packet)
open HayateArchive (State Book calls table cache ids tapes flagged)
open HayateNative (Batch Fused Prefixed Switching)
open HayateAuthenticated (Main Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

open HayateFull (Integrity probability)
open HayateFullEvents (event restrict mono)
open HayateXofReader (Verifier)
open HayateFinitePath (Reads)
open HayateClean (Work)
open HayateByteDomain (X)
open HayateLong (Circuit)
open HayateCommands (Driver)
open HayateCommandSecurity (output)
open HayateReference (machine start claim finish)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateSubmissions (single16 single17 singleKey fusedData prefixData keyData)
open HayatePublicMessages (main key)
open HayateCommandRun (setup)
open HayateReference (recorded)
open HayateDecodedCheck (direct accept)

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (driver : Driver S) (app : Input) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)
    (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)

include fit isParent hq cap

theorem protocol16 (u : Batch)
    (rot : Decoder (main prof u.limits.2.1 u.size) (fusedData (g := g) u))
    (sw : Decoder (key prof u.limits.2.1 u.size) (keyData (g := h) u))
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.1 u.size (fusedData (g := g) u) (keyData (g := h) u)
        rot sw false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine direct u.limits.2.1 u.size (fusedData (g := g) u) (keyData (g := h) u) rot sw false
    domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out)
    (by decide) (by have := u.limits.1; omega) (by decide) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol16 prof u) ?_
  exact HayateReference.protocol16 driver app p steps q init verify fit isParent domain hq cap prof u
    (policy _ (fusedData (g := g) u) (by decide) (by have := u.limits.1; omega) rot)
    (policy _ (keyData (g := h) u) (by decide) (by have := u.limits.1; omega) sw) fallback out

theorem protocol17 (u : Batch)
    (rot : Decoder (main prof u.limits.2.2 u.size) (prefixData (g := g) u))
    (sw : Decoder (key prof u.limits.2.2 u.size) (keyData (g := h) u))
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size (prefixData (g := g) u) (keyData (g := h) u)
        rot sw true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine direct u.limits.2.2 u.size (prefixData (g := g) u) (keyData (g := h) u) rot sw true
    domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out)
    (by decide) (by have := u.limits.1; omega) (by decide) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol17 prof u) ?_
  exact HayateReference.protocol17 driver app p steps q init verify fit isParent domain hq cap prof u
    (policy _ (prefixData (g := g) u) (by decide) (by have := u.limits.1; omega) rot)
    (policy _ (keyData (g := h) u) (by decide) (by have := u.limits.1; omega) sw) fallback out

theorem one16
    (rot : Decoder (main (r := 162) (k := 1) prof (by decide) (by decide)) (single16 (g := g)))
    (sw : Decoder (key (r := 162) (k := 1) prof (by decide) (by decide)) (singleKey (g := h)))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (single16 (g := g)) (singleKey (g := h))
        rot sw false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine direct (by decide) (by decide) (single16 (g := g)) (singleKey (g := h)) rot sw false
    domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out)
    (by decide) (by decide) (by decide) (by decide)
    (HayateDrawCharges.one16 prof) ?_
  exact HayateReference.one16 driver app p steps q init verify fit isParent domain hq cap prof
    (policy _ (single16 (g := g)) (by decide) (by decide) rot)
    (policy _ (singleKey (g := h)) (by decide) (by decide) sw) fallback out

theorem one17
    (rot : Decoder (main (r := 156) (k := 1) prof (by decide) (by decide)) (single17 (g := g)))
    (sw : Decoder (key (r := 156) (k := 1) prof (by decide) (by decide)) (singleKey (g := h)))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (single17 (g := g)) (singleKey (g := h))
        rot sw true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine direct (by decide) (by decide) (single17 (g := g)) (singleKey (g := h)) rot sw true
    domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out)
    (by decide) (by decide) (by decide) (by decide)
    (HayateDrawCharges.one17 prof) ?_
  exact HayateReference.one17 driver app p steps q init verify fit isParent domain hq cap prof
    (policy _ (single17 (g := g)) (by decide) (by decide) rot)
    (policy _ (singleKey (g := h)) (by decide) (by decide) sw) fallback out

end
end FormalProof4FHE.HasteBoots.HayateChecked
