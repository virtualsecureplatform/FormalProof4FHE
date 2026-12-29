module
public import FormalProof4FHE.HasteBoots.HayateProfileResult
public import FormalProof4FHE.HasteBoots.HayateNativeHeaders

@[expose] public section
/-!
# PQ128 integrity with the native trusted profile

The application identifier and every parameter hash preimage are
computed from the registered layout and blowup. Use the inspected
bound directly, or transfer to the ordinary decision by providing
coverage or an explicit allowance for the uncovered executions.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileSecurity

open HayateProfileResult (Guarantee prove)
open HayateProfileBytes (app fits distinct)
open HayateParameterBytes (parameters)
open HayateLoggedReader (rotate switch)
open HayateStatementReader (rotation switching)
open HayateStatementWords (Key)
open InputIndexedOracle (Input)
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
    (driver : Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → Digest × S) (verify : S → Prop)
    (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile) (key : Key) (wire : S → Input)

include hq cap

theorem protocol16 (u : Batch)
    (fallback : Claim u.gates) (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Guarantee u.limits.2.1 u.size
      (HayateClaimRoles.fused (g := g) prof u
        (rotate u.bits (rotation .fused u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
        (switch .fused u.bits (switching .fused u.gates u.size key)))
      false domain .fused key u.bits wire fallback out driver p steps q init verify := by
  exact prove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HayateDrawCharges.protocol16 prof u)
    (HayateNativeHeaders.fused u _)
    (HayateNativeHeaders.keys .fused u _ false _)
    (HayateStatementSecurity.protocol16 driver app p steps q init verify fits distinct domain hq cap
      prof (parameters prof) key u fallback out)

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Guarantee u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      true domain .prefixed key u.bits wire fallback out driver p steps q init verify := by
  exact prove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HayateDrawCharges.protocol17 prof u)
    (HayateNativeHeaders.prefixed u _)
    (HayateNativeHeaders.keys .prefixed u _ true _)
    (HayateStatementSecurity.protocol17 driver app p steps q init verify fits distinct domain hq cap
      prof (parameters prof) key u fallback out)

theorem one16
    (fallback : Claim 1) (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Guarantee (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      false domain .fused key 0 wire fallback out driver p steps q init verify := by
  exact prove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HayateDrawCharges.one16 prof)
    (HayateNativeHeaders.one16 _)
    (HayateNativeHeaders.oneKey .fused _ false _)
    (HayateStatementSecurity.one16 driver app p steps q init verify fits distinct domain hq cap
      prof (parameters prof) key fallback out)

theorem one17
    (fallback : Claim 1) (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Guarantee (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      true domain .prefixed key 0 wire fallback out driver p steps q init verify := by
  exact prove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HayateDrawCharges.one17 prof)
    (HayateNativeHeaders.one17 _)
    (HayateNativeHeaders.oneKey .prefixed _ true _)
    (HayateStatementSecurity.one17 driver app p steps q init verify fits distinct domain hq cap
      prof (parameters prof) key fallback out)

end
end FormalProof4FHE.HasteBoots.HayateProfileSecurity
