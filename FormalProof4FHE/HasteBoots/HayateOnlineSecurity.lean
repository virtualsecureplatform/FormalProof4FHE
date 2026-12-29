module
public import FormalProof4FHE.HasteBoots.HayateOnlineResult
public import FormalProof4FHE.HasteBoots.HayateProfileSecurity

@[expose] public section
/-!
# PQ128 integrity with an evaluation key and an online opening test

Both stages run in the charged verifier. The setup uses the public
evaluation key, the layout profile and the byte oracle of the experiment.
No commitment, digest or pre-populated hash database is an input.
-/
namespace FormalProof4FHE.HasteBoots.HayateOnlineSecurity

open HayateOnlineResult (Guarantee prove)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State driver wire)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateNative (Batch Fused Prefixed Switching)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Driver)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 27000

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : State S → Prop)
    (limit : 1830 ≤ n) (hq : q ≤ 2^64)
    (prof : Protocol16BlowupProfile) (cap : cost prof + steps ≤ 2^40) (key : Key)

local notation "domain" => (Nat.le_trans (by decide : 34 ≤ 1830) limit)

include hq cap

theorem protocol16 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Guarantee .fused u.limits.2.1 u.size
      (HayateClaimRoles.fused (g := g) prof u
        (rotate u.bits (rotation .fused u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
        (switch .fused u.bits (switching .fused u.gates u.size key)))
      false domain key u.bits fallback out d p steps q init verify := by
  exact prove .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (HayateProfileSecurity.protocol16 (driver prof d) p (cost prof + steps) q
      (HayatePreprocessed.init prof key init) verify domain hq cap prof key wire u fallback out)

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Guarantee .prefixed u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      true domain key u.bits fallback out d p steps q init verify := by
  exact prove .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (HayateProfileSecurity.protocol17 (driver prof d) p (cost prof + steps) q
      (HayatePreprocessed.init prof key init) verify domain hq cap prof key wire u fallback out)

theorem one16
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Guarantee .fused (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      false domain key 0 fallback out d p steps q init verify := by
  exact prove .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (HayateProfileSecurity.one16 (driver prof d) p (cost prof + steps) q
      (HayatePreprocessed.init prof key init) verify domain hq cap prof key wire fallback out)

theorem one17
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Guarantee .prefixed (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      true domain key 0 fallback out d p steps q init verify := by
  exact prove .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (HayateProfileSecurity.one17 (driver prof d) p (cost prof + steps) q
      (HayatePreprocessed.init prof key init) verify domain hq cap prof key wire fallback out)

end
end FormalProof4FHE.HasteBoots.HayateOnlineSecurity
