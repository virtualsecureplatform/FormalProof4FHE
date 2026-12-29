module
public import FormalProof4FHE.HasteBoots.HayateQueryPq128
public import FormalProof4FHE.HasteBoots.HayatePublicResult
public import FormalProof4FHE.HasteBoots.HayateNativeHeaders

@[expose] public section
/-!
# Native security from the number of calls in accepting runs

Each successful execution may do arbitrary local work within its
public clock. Count all setup and proof calls, including duplicates.
-/
namespace FormalProof4FHE.HasteBoots.HayateCallSecurity

open HayatePublicResult (Guarantee proveWith)
open HayatePublicStart (verifier start)
open HayateQueryEvents (Within)
open HayateReference (finish)
open HayateParameterBytes (parameters)
open HayatePreprocess (Setup cost)
open HayatePreprocessed (State)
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
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 27000

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (d : Setup → Driver S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : State S → Prop)
    (limit : 1830 ≤ n) (hq : q ≤ 2^64)
    (prof : Protocol16BlowupProfile) (key : Key)
    (cap : Within (verifier n prof d) (cost prof + steps) (2^40)
      (start prof key ∘ init) (finish verify))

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
  refine proveWith .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol16 prof u) ?_ ?_
    (HayateNativeHeaders.fused u _)
    (HayateNativeHeaders.keys .fused u _ false _) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.fused (pr := parameters prof)
      (a := rotation .fused u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .fused u.gates u.size key) (v := .fused) u
      t.1 t.2 u.limits.2.1 false w ok
  intro accept ok sub
  exact HayateQueryPq128.protocol16 _ p (cost prof + steps) q _ accept domain hq
    (HayateQueryPq128.captured _ _ _ _ cap accept sub) prof u _ ok

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Guarantee .prefixed u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      true domain key u.bits fallback out d p steps q init verify := by
  refine proveWith .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (by have := u.limits.1; omega) (by have := u.limits.1; omega)
    (HayateDrawCharges.protocol17 prof u) ?_ ?_
    (HayateNativeHeaders.prefixed u _)
    (HayateNativeHeaders.keys .prefixed u _ true _) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.prefixed (pr := parameters prof)
      (a := rotation .prefixed u.gates u.size key) u t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.keys (pr := parameters prof)
      (a := switching .prefixed u.gates u.size key) (v := .prefixed) u
      t.1 t.2 u.limits.2.2 true w ok
  intro accept ok sub
  exact HayateQueryPq128.protocol17 _ p (cost prof + steps) q _ accept domain hq
    (HayateQueryPq128.captured _ _ _ _ cap accept sub) prof u _ ok

theorem one16
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Guarantee .fused (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      false domain key 0 fallback out d p steps q init verify := by
  refine proveWith .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (by decide) (by decide)
    (HayateDrawCharges.one16 prof) ?_ ?_
    (HayateNativeHeaders.one16 _)
    (HayateNativeHeaders.oneKey .fused _ false _) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one16 (pr := parameters prof)
      (a := rotation .fused 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .fused 1 (by decide) key) (v := .fused)
      t.1 t.2 (by decide : 162 ≤ 138*1024+192) false w ok
  intro accept ok sub
  exact HayateQueryPq128.one16 _ p (cost prof + steps) q _ accept domain hq
    (HayateQueryPq128.captured _ _ _ _ cap accept sub) prof _ ok

theorem one17
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Guarantee .prefixed (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      true domain key 0 fallback out d p steps q init verify := by
  refine proveWith .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify rfl rfl limit
    (by decide) (by decide)
    (HayateDrawCharges.one17 prof) ?_ ?_
    (HayateNativeHeaders.one17 _)
    (HayateNativeHeaders.oneKey .prefixed _ true _) ?_
  · exact fun t w _ _ _ ok => HayateNativeLeaves.one17 (pr := parameters prof)
      (a := rotation .prefixed 1 (by decide) key) t.1 t.2 w ok
  · exact fun t w _ _ _ ok => HayateNativeLeaves.oneKey (pr := parameters prof)
      (a := switching .prefixed 1 (by decide) key) (v := .prefixed)
      t.1 t.2 (by decide : 156 ≤ 138*1024+192) true w ok
  intro accept ok sub
  exact HayateQueryPq128.one17 _ p (cost prof + steps) q _ accept domain hq
    (HayateQueryPq128.captured _ _ _ _ cap accept sub) prof _ ok

end
end FormalProof4FHE.HasteBoots.HayateCallSecurity
