module
public import FormalProof4FHE.HasteBoots.HayateStatementTransfer

@[expose] public section
/-!
# Integrity with a fixed public evaluation key and parsed parent statements

Each reader uses just the page at the current query and the tape history.
The bound applies to the caller's original pair of operands in both layouts.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementSecurity

open HayateLeafCheck (accept)
open HayateStatementTransfer (packet reports transfer)
open HayatePublicClaim (normal)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open InputIndexedOracle (Input)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateFull (Integrity)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open HayateCommandSecurity (output)
open HayateReference (machine start claim finish)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateParameterLog (Parameters)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (driver : Driver S) (app : Input) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (fit : app.length < lengthLimit) (isParent : app ≠ HayateChildren.app)
    (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile) (params : Parameters) (key : Key)

include fit isParent hq cap

theorem protocol16 (u : Batch)
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.1 u.size (HayateLoggedReader.fused (g := g) prof params u (rotation .fused u.gates u.size key))
        (HayateLoggedReader.keys (g := h) prof params .fused u u.limits.2.1 false
          (switching .fused u.gates u.size key))
        false domain (output (normal .fused fallback) (packet .fused out)) (finish verify))
      (claim fallback out) := by
  exact transfer .fused _ _ _ _ _ _ (claim fallback out) _ (reports .fused fallback out)
    (HayateLeafSecurity.protocol16 driver app p steps q init verify fit isParent domain hq cap
      prof params u (rotation .fused u.gates u.size key) (switching .fused u.gates u.size key)
      (normal .fused fallback) (packet .fused out))

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size (HayateLoggedReader.prefixed (g := g) prof params u (rotation .prefixed u.gates u.size key))
        (HayateLoggedReader.keys (g := h) prof params .prefixed u u.limits.2.2 true
          (switching .prefixed u.gates u.size key))
        true domain (output (normal .prefixed fallback) (packet .prefixed out)) (finish verify))
      (claim fallback out) := by
  exact transfer .prefixed _ _ _ _ _ _ (claim fallback out) _ (reports .prefixed fallback out)
    (HayateLeafSecurity.protocol17 driver app p steps q init verify fit isParent domain hq cap
      prof params u (rotation .prefixed u.gates u.size key) (switching .prefixed u.gates u.size key)
      (normal .prefixed fallback) (packet .prefixed out))

theorem one16
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateLoggedReader.one16 (g := g) prof params (rotation .fused 1 (by decide) key))
        (HayateLoggedReader.oneKey (g := h) prof params .fused (by decide : 162 ≤ 138*1024+192) false
          (switching .fused 1 (by decide) key))
        false domain (output (normal .fused fallback) (packet .fused out)) (finish verify))
      (claim fallback out) := by
  exact transfer .fused _ _ _ _ _ _ (claim fallback out) _ (reports .fused fallback out)
    (HayateLeafSecurity.one16 driver app p steps q init verify fit isParent domain hq cap
      prof params (rotation .fused 1 (by decide) key) (switching .fused 1 (by decide) key)
      (normal .fused fallback) (packet .fused out))

theorem one17
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateLoggedReader.one17 (g := g) prof params (rotation .prefixed 1 (by decide) key))
        (HayateLoggedReader.oneKey (g := h) prof params .prefixed (by decide : 156 ≤ 138*1024+192) true
          (switching .prefixed 1 (by decide) key))
        true domain (output (normal .prefixed fallback) (packet .prefixed out)) (finish verify))
      (claim fallback out) := by
  exact transfer .prefixed _ _ _ _ _ _ (claim fallback out) _ (reports .prefixed fallback out)
    (HayateLeafSecurity.one17 driver app p steps q init verify fit isParent domain hq cap
      prof params (rotation .prefixed 1 (by decide) key) (switching .prefixed 1 (by decide) key)
      (normal .prefixed fallback) (packet .prefixed out))

end
end FormalProof4FHE.HasteBoots.HayateStatementSecurity
