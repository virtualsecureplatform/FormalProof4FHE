module
public import FormalProof4FHE.HasteBoots.HayateWireEvents
public import FormalProof4FHE.HasteBoots.HayatePublicSecurity

@[expose] public section
/-!
# Public NAND programs with verifier-generated setup

One event covers all gate ciphertexts and public outputs, as well
as failure to extract the trace. The theorem uses the program and
the key supplied by the application. Both layouts use stride one.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicProgram

open HayateOnlineResult (check)
open HayateWireSelectors (Program)
open HayateWirePacket (Data packet decision)
open HayateWireEvents (Bound bound)
open HayatePublicStart (verifier start)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 27000

variable {n g h l i o : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : State S → Prop)
    (limit : 1830 ≤ n) (hq : q ≤ 2^64)
    (prof : Protocol16BlowupProfile) (cap : cost prof + steps ≤ 2^40) (key : Key)

local notation "domain" => (Nat.le_trans (by decide : 34 ≤ 1830) limit)

include hq cap

theorem protocol16 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .fused u.limits.2.1 u.size
        (HayateClaimRoles.fused (g := g) prof u
          (rotate u.bits (rotation .fused u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
          (switch .fused u.bits (switching .fused u.gates u.size key)))
        false domain key u.bits fallback (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayatePublicSecurity.protocol16 d p steps q init (decision prog load verify) limit hq
      prof cap key u fallback (packet prog key fallback load)).inspected

theorem protocol17 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .prefixed u.limits.2.2 u.size
        (HayateClaimRoles.prefixed (g := g) prof u
          (rotate u.bits (rotation .prefixed u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
          (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
        true domain key u.bits fallback (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayatePublicSecurity.protocol17 d p steps q init (decision prog load verify) limit hq
      prof cap key u fallback (packet prog key fallback load)).inspected

theorem one16
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .fused (by decide) (by decide)
        (HayateClaimRoles.one16 (g := g) prof
          (rotate 0 (rotation .fused 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
          (switch .fused 0 (switching .fused 1 (by decide) key)))
        false domain key 0 fallback (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayatePublicSecurity.one16 d p steps q init (decision prog load verify) limit hq
      prof cap key fallback (packet prog key fallback load)).inspected

theorem one17
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Bound prog key load (verifier n prof d) p (cost prof + steps) q (start prof key ∘ init) verify
      (check .prefixed (by decide) (by decide)
        (HayateClaimRoles.one17 (g := g) prof
          (rotate 0 (rotation .prefixed 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
          (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
        true domain key 0 fallback (packet prog key fallback load)) := by
  exact bound _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (HayatePublicSecurity.one17 d p steps q init (decision prog load verify) limit hq
      prof cap key fallback (packet prog key fallback load)).inspected

end
end FormalProof4FHE.HasteBoots.HayatePublicProgram
