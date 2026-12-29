module
public import FormalProof4FHE.HasteBoots.HayateReference

@[expose] public section
/-!
# Compact verification driven by the native commands

The driver and the optional decoding of its output are arbitrary.
A fixed binding announcement format is used for each role. The
predicate accepts only executions covered by the local inspection,
including its charged branches. There is no hypothesis on accepted
runs or externally supplied log.
-/
namespace FormalProof4FHE.HasteBoots.HayateReference

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateCommands (Driver Mode verifier)
open HayateCommandSecurity (output)
open HayateCommandRun (setup begin)
open HayateByteDomain (D X)
open HayateXofReader (Verifier run)
open HayateArchive (State book capture boot)
open HayateClean (Work)
open HayateFull (Integrity)
open HayateInspection (histories report accept)
open HayatePublication (Policy)
open HayateLong (Circuit)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

variable {n g h l k : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (driver : Driver S) (app : Input) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)

include fit isParent hq cap

theorem protocol16 (u : Batch)
    (first : Policy (fused (g := g) prof u)) (second : Policy (switching (g := h) prof u))
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.1 u.size first second domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayatePq128.protocol16 _ p steps q _ _ domain hq cap prof u (report (output fallback out))
    (HayateInspection.conforms _ _ first second domain _ _ steps _ _
      (reads driver app steps init verify)
      (linked driver app steps init verify fit isParent))

theorem protocol17 (u : Batch)
    (first : Policy (prefixed (g := g) prof u)) (second : Policy (switching (g := h) prof u))
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size first second domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayatePq128.protocol17 _ p steps q _ _ domain hq cap prof u (report (output fallback out))
    (HayateInspection.conforms _ _ first second domain _ _ steps _ _
      (reads driver app steps init verify)
      (linked driver app steps init verify fit isParent))

theorem one16
    (first : Policy (single16 (g := g) prof)) (second : Policy (singleKey (g := h) prof))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) first second domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayatePq128.one16 _ p steps q _ _ domain hq cap prof (report (output fallback out))
    (HayateInspection.conforms _ _ first second domain _ _ steps _ _
      (reads driver app steps init verify)
      (linked driver app steps init verify fit isParent))

theorem one17
    (first : Policy (single17 (g := g) prof)) (second : Policy (singleKey (g := h) prof))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) first second domain (output fallback out) (finish verify))
      (claim fallback out) :=
  HayatePq128.one17 _ p steps q _ _ domain hq cap prof (report (output fallback out))
    (HayateInspection.conforms _ _ first second domain _ _ steps _ _
      (reads driver app steps init verify)
      (linked driver app steps init verify fit isParent))

end
end FormalProof4FHE.HasteBoots.HayateReference
