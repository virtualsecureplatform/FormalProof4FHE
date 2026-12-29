module
public import FormalProof4FHE.HasteBoots.HayateGeometrySecurity
public import FormalProof4FHE.HasteBoots.HayatePackedReader

@[expose] public section
/-!
# PQ128 with packed equations generated from PBS claims

The readers receive the public statement, handoff and outputs
along with the commitment and parameter identifiers. Each reader
constructs the packed sources, lookup requests and table plan,
and parses the remaining phase data from the transcript.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedSecurity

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

open HayateNativeReader (Context reader)
open HayateSparseReader (fill fillKey)
open HayatePackedReader (FusedPlan PrefixPlan KeyPlan One16 One17 OneKey)

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (driver : Driver S) (app : Input) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)
    (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)

include fit isParent hq cap

theorem protocol16 (u : Batch)
    (rot : Context (FusedPlan u)) (sw : Context (KeyPlan .fused u))
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.1 u.size (fusedData (g := g) u) (keyData (g := h) u)
        (reader 0 (HayateNativeReader.fused (g := g) prof u)
          (fill u.gates (HayateRegistryReader.fused u (HayateGeometryReader.fused u
            (HayatePackedReader.fused u rot)))))
        (reader 1 (HayateNativeReader.switching (g := h) prof u u.limits.2.1 false)
          (fillKey u.gates (HayateRegistryReader.keys .fused u (HayateGeometryReader.keys u
            (HayatePackedReader.keys u sw)))))
        false domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayateGeometrySecurity.protocol16 driver app p steps q init verify fit isParent domain hq cap prof u
    (HayatePackedReader.fused u rot) (HayatePackedReader.keys u sw) fallback out

theorem protocol17 (u : Batch)
    (rot : Context (PrefixPlan u)) (sw : Context (KeyPlan .prefixed u))
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size (prefixData (g := g) u) (keyData (g := h) u)
        (reader 0 (HayateNativeReader.prefixed (g := g) prof u)
          (fill u.gates (HayateRegistryReader.prefixed u (HayateGeometryReader.prefixed u
            (HayatePackedReader.prefixed u rot)))))
        (reader 1 (HayateNativeReader.switching (g := h) prof u u.limits.2.2 true)
          (fillKey u.gates (HayateRegistryReader.keys .prefixed u (HayateGeometryReader.keys u
            (HayatePackedReader.keys u sw)))))
        true domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayateGeometrySecurity.protocol17 driver app p steps q init verify fit isParent domain hq cap prof u
    (HayatePackedReader.prefixed u rot) (HayatePackedReader.keys u sw) fallback out

theorem one16
    (rot : Context One16) (sw : Context (OneKey .fused))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (single16 (g := g)) (singleKey (g := h))
        (reader 0 (HayateNativeReader.one16 (g := g) prof)
          (fill 1 (HayateRegistryReader.one16 (HayateGeometryReader.one16
            (HayatePackedReader.one16 rot)))))
        (reader 1 (HayateNativeReader.oneKey (g := h) prof (r := 162) (by decide) false)
          (fillKey 1 (HayateRegistryReader.oneKey .fused (HayateGeometryReader.oneKey
            (HayatePackedReader.oneKey sw)))))
        false domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayateGeometrySecurity.one16 driver app p steps q init verify fit isParent domain hq cap prof
    (HayatePackedReader.one16 rot) (HayatePackedReader.oneKey sw) fallback out

theorem one17
    (rot : Context One17) (sw : Context (OneKey .prefixed))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (single17 (g := g)) (singleKey (g := h))
        (reader 0 (HayateNativeReader.one17 (g := g) prof)
          (fill 1 (HayateRegistryReader.one17 (HayateGeometryReader.one17
            (HayatePackedReader.one17 rot)))))
        (reader 1 (HayateNativeReader.oneKey (g := h) prof (r := 156) (by decide) true)
          (fillKey 1 (HayateRegistryReader.oneKey .prefixed (HayateGeometryReader.oneKey
            (HayatePackedReader.oneKey sw)))))
        true domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayateGeometrySecurity.one17 driver app p steps q init verify fit isParent domain hq cap prof
    (HayatePackedReader.one17 rot) (HayatePackedReader.oneKey sw) fallback out

end
end FormalProof4FHE.HasteBoots.HayatePackedSecurity
