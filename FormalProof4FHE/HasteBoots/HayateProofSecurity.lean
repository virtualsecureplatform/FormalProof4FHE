module
public import FormalProof4FHE.HasteBoots.HayateCallSecurity
public import FormalProof4FHE.HasteBoots.HayateProofRecord
public import FormalProof4FHE.HasteBoots.HayateProofOnly

@[expose] public section
/-!
# Public-key security after discarding the setup record

The online inspection sees the retained setup result and the
proof record. The budget still includes both phases. The four
statements instantiate the concrete readers for both roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofSecurity

open HayateProofRecord (Bound bound)
open HayateQueryEvents (Within)
open HayatePublicStart (verifier start)
open HayateProofOnly (covered)
open HayateProfileResult (report)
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
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (covered .fused u.limits.2.1 u.size
      (HayateClaimRoles.fused (g := g) prof u
        (rotate u.bits (rotation .fused u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
        (switch .fused u.bits (switching .fused u.gates u.size key)))
      false domain key u.bits fallback out) (report fallback out) := by
  have h := HayateCallSecurity.protocol16 d p steps q init verify limit hq prof key cap u fallback out
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  exact HayateProofOnly.inspected .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit h

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (covered .prefixed u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      true domain key u.bits fallback out) (report fallback out) := by
  have h := HayateCallSecurity.protocol17 d p steps q init verify limit hq prof key cap u fallback out
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  exact HayateProofOnly.inspected .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit h

theorem one16
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (covered .fused (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      false domain key 0 fallback out) (report fallback out) := by
  have h := HayateCallSecurity.one16 d p steps q init verify limit hq prof key cap fallback out
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  exact HayateProofOnly.inspected .fused _ _ _ _ _ _ _ _ _ _ d p steps q init verify
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit h

theorem one17
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (covered .prefixed (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      true domain key 0 fallback out) (report fallback out) := by
  have h := HayateCallSecurity.one17 d p steps q init verify limit hq prof key cap fallback out
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  exact HayateProofOnly.inspected .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init verify
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit h

end
end FormalProof4FHE.HasteBoots.HayateProofSecurity
