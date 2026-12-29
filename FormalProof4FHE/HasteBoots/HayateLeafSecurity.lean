module
public import FormalProof4FHE.HasteBoots.HayateLoggedSecurity
public import FormalProof4FHE.HasteBoots.HayateLeafCheck
public import FormalProof4FHE.HasteBoots.HayateNativeLeaves

@[expose] public section
/-!
# PQ128 integrity with numerical leaf checks

The terminal check uses the exact child source vector at the
completed GKR point. The earlier parent replies and ordered
requests certify the opening used in both proof segments.
-/
namespace FormalProof4FHE.HasteBoots.HayateLeafSecurity

open HayateLeafCheck (accept transfer)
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
open HayateReference (machine start claim finish recorded)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateCommandRun (setup)
open HayateLoggedReader (Primary Secondary)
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
    (prof : Protocol16BlowupProfile) (params : Parameters)

include fit isParent hq cap

theorem protocol16 (u : Batch)
    (rot : Primary .fused u.gates) (sw : Secondary u.gates)
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.1 u.size (HayateLoggedReader.fused (g := g) prof params u rot)
        (HayateLoggedReader.keys (g := h) prof params .fused u u.limits.2.1 false sw)
        false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer u.limits.2.1 u.size (HayateLoggedReader.fused (g := g) prof params u rot)
    (HayateLoggedReader.keys (g := h) prof params .fused u u.limits.2.1 false sw)
    false domain (output fallback out) ?_ ?_
    (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.fused (pr := params) (a := rot)
      u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := params) (a := sw) (v := .fused)
      u t.1 t.2 u.limits.2.1 false w ok
  exact HayateLoggedSecurity.protocol16 driver app p steps q init verify fit isParent domain hq cap
    prof params u rot sw fallback out

theorem protocol17 (u : Batch)
    (rot : Primary .prefixed u.gates) (sw : Secondary u.gates)
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size (HayateLoggedReader.prefixed (g := g) prof params u rot)
        (HayateLoggedReader.keys (g := h) prof params .prefixed u u.limits.2.2 true sw)
        true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer u.limits.2.2 u.size (HayateLoggedReader.prefixed (g := g) prof params u rot)
    (HayateLoggedReader.keys (g := h) prof params .prefixed u u.limits.2.2 true sw)
    true domain (output fallback out) ?_ ?_
    (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.prefixed (pr := params) (a := rot)
      u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := params) (a := sw) (v := .prefixed)
      u t.1 t.2 u.limits.2.2 true w ok
  exact HayateLoggedSecurity.protocol17 driver app p steps q init verify fit isParent domain hq cap
    prof params u rot sw fallback out

theorem one16
    (rot : Primary .fused 1) (sw : Secondary 1)
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateLoggedReader.one16 (g := g) prof params rot)
        (HayateLoggedReader.oneKey (g := h) prof params .fused (by decide : 162 ≤ 138*1024+192) false sw)
        false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer (by decide) (by decide) (HayateLoggedReader.one16 (g := g) prof params rot)
    (HayateLoggedReader.oneKey (g := h) prof params .fused (by decide : 162 ≤ 138*1024+192) false sw)
    false domain (output fallback out) ?_ ?_
    (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one16 (pr := params) (a := rot)
      t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := params) (a := sw) (v := .fused)
      t.1 t.2 (by decide : 162 ≤ 138*1024+192) false w ok
  exact HayateLoggedSecurity.one16 driver app p steps q init verify fit isParent domain hq cap
    prof params rot sw fallback out

theorem one17
    (rot : Primary .prefixed 1) (sw : Secondary 1)
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateLoggedReader.one17 (g := g) prof params rot)
        (HayateLoggedReader.oneKey (g := h) prof params .prefixed (by decide : 156 ≤ 138*1024+192) true sw)
        true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer (by decide) (by decide) (HayateLoggedReader.one17 (g := g) prof params rot)
    (HayateLoggedReader.oneKey (g := h) prof params .prefixed (by decide : 156 ≤ 138*1024+192) true sw)
    true domain (output fallback out) ?_ ?_
    (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one17 (pr := params) (a := rot)
      t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := params) (a := sw) (v := .prefixed)
      t.1 t.2 (by decide : 156 ≤ 138*1024+192) true w ok
  exact HayateLoggedSecurity.one17 driver app p steps q init verify fit isParent domain hq cap
    prof params rot sw fallback out

end
end FormalProof4FHE.HasteBoots.HayateLeafSecurity
