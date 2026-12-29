module
public import FormalProof4FHE.HasteBoots.HayateClaimRoles
public import FormalProof4FHE.HasteBoots.HayateClaimCheck
public import FormalProof4FHE.HasteBoots.HayateChecked

@[expose] public section
/-!
# PQ128 integrity with public key checks and the recovered claim

The role readers can depend on the recorded page and earlier tapes.
Acceptance compares the decoded claims and messages with the packet
and checks the pinned key rows, equations and openings. The certificate
for each role follows from these tests.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimSecurity

open HayateClaimCheck (accept transfer)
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
open HayateNativeReader (Context)
open HayatePackedReader (FusedPlan PrefixPlan KeyPlan One16 One17 OneKey)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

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
      (accept u.limits.2.1 u.size (HayateClaimRoles.fused (g := g) prof u rot)
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false sw)
        false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer u.limits.2.1 u.size (HayateClaimRoles.fused (g := g) prof u rot)
    (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false sw)
    false domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  exact HayateChecked.protocol16 driver app p steps q init verify fit isParent domain hq cap prof u
    (HayateClaimRoles.fused (g := g) prof u rot).parse
    (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false sw).parse fallback out

theorem protocol17 (u : Batch)
    (rot : Context (PrefixPlan u)) (sw : Context (KeyPlan .prefixed u))
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Integrity (machine driver) steps p q (start app init)
      (accept u.limits.2.2 u.size (HayateClaimRoles.prefixed (g := g) prof u rot)
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true sw)
        true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer u.limits.2.2 u.size (HayateClaimRoles.prefixed (g := g) prof u rot)
    (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true sw)
    true domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  exact HayateChecked.protocol17 driver app p steps q init verify fit isParent domain hq cap prof u
    (HayateClaimRoles.prefixed (g := g) prof u rot).parse
    (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true sw).parse fallback out

theorem one16
    (rot : Context One16) (sw : Context (OneKey .fused))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateClaimRoles.one16 (g := g) prof rot)
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false sw)
        false domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer (by decide) (by decide) (HayateClaimRoles.one16 (g := g) prof rot)
    (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false sw)
    false domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  exact HayateChecked.one16 driver app p steps q init verify fit isParent domain hq cap prof
    (HayateClaimRoles.one16 (g := g) prof rot).parse
    (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false sw).parse fallback out

theorem one17
    (rot : Context One17) (sw : Context (OneKey .prefixed))
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Integrity (machine driver) steps p q (start app init)
      (accept (by decide) (by decide) (HayateClaimRoles.one17 (g := g) prof rot)
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true sw)
        true domain (output fallback out) (finish verify))
      (claim fallback out) := by
  refine transfer (by decide) (by decide) (HayateClaimRoles.one17 (g := g) prof rot)
    (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true sw)
    true domain (output fallback out) (HayateCommands.verifier n driver) steps p q (setup app init)
    (finish verify) (recorded driver app steps init verify) (claim fallback out) ?_
  exact HayateChecked.one17 driver app p steps q init verify fit isParent domain hq cap prof
    (HayateClaimRoles.one17 (g := g) prof rot).parse
    (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true sw).parse fallback out

end
end FormalProof4FHE.HasteBoots.HayateClaimSecurity
