module
public import FormalProof4FHE.HasteBoots.HayateCallSecurity
public import FormalProof4FHE.HasteBoots.HayateProofOnly
public import FormalProof4FHE.HasteBoots.HayateProofWires

@[expose] public section
/-!
# Fixed NAND programs on the proof-only verifier

The selectors are checked against the public program. A single
bound covers every gate, all selected outputs and extraction.
-/
namespace FormalProof4FHE.HasteBoots.HayateProofProgram

open HayateProofOnly (covered)
open HayateWireSelectors (Program)
open HayateWirePacket (Data packet decision)
open HayateProofWires (Bound bound)
open HayateQueryEvents (Within)
open HayateReference (finish)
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
    (prof : Protocol16BlowupProfile) (key : Key)

local notation "domain" => (Nat.le_trans (by decide : 34 ≤ 1830) limit)

include hq

theorem protocol16 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (cap : Within (verifier n prof d) (cost prof + steps) (2^40)
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof) steps q (start prof key ∘ init) verify
      (covered .fused u.limits.2.1 u.size
        (HayateClaimRoles.fused (g := g) prof u
          (rotate u.bits (rotation .fused u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
          (switch .fused u.bits (switching .fused u.gates u.size key)))
        false domain key u.bits fallback (packet prog key fallback load)) := by
  have result := HayateCallSecurity.protocol16 d p steps q init (decision prog load verify)
    limit hq prof key cap u fallback (packet prog key fallback load)
  refine bound _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (fun w i => HayatePublicTrace.count n prof key d w (init i) limit) ?_
  exact HayateProofOnly.inspected .fused _ _ _ _ _ _ _ _ _ _ d p steps q init
    (decision prog load verify)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit result

theorem protocol17 (u : Batch)
    (prog : Program i u.gates o) (fallback : Claim u.gates)
    (load : State S → Data (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (cap : Within (verifier n prof d) (cost prof + steps) (2^40)
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof) steps q (start prof key ∘ init) verify
      (covered .prefixed u.limits.2.2 u.size
        (HayateClaimRoles.prefixed (g := g) prof u
          (rotate u.bits (rotation .prefixed u.gates u.size key)))
        (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
          (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
        true domain key u.bits fallback (packet prog key fallback load)) := by
  have result := HayateCallSecurity.protocol17 d p steps q init (decision prog load verify)
    limit hq prof key cap u fallback (packet prog key fallback load)
  refine bound _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (fun w i => HayatePublicTrace.count n prof key d w (init i) limit) ?_
  exact HayateProofOnly.inspected .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init
    (decision prog load verify)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit result

theorem one16
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (cap : Within (verifier n prof d) (cost prof + steps) (2^40)
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof) steps q (start prof key ∘ init) verify
      (covered .fused (by decide) (by decide)
        (HayateClaimRoles.one16 (g := g) prof
          (rotate 0 (rotation .fused 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
          (switch .fused 0 (switching .fused 1 (by decide) key)))
        false domain key 0 fallback (packet prog key fallback load)) := by
  have result := HayateCallSecurity.one16 d p steps q init (decision prog load verify)
    limit hq prof key cap fallback (packet prog key fallback load)
  refine bound _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (fun w i => HayatePublicTrace.count n prof key d w (init i) limit) ?_
  exact HayateProofOnly.inspected .fused _ _ _ _ _ _ _ _ _ _ d p steps q init
    (decision prog load verify)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit result

theorem one17
    (prog : Program i 1 o) (fallback : Claim 1)
    (load : State S → Data (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (cap : Within (verifier n prof d) (cost prof + steps) (2^40)
      (start prof key ∘ init) (finish (decision prog load verify))) :
    Bound prog key load (verifier n prof d) p (cost prof) steps q (start prof key ∘ init) verify
      (covered .prefixed (by decide) (by decide)
        (HayateClaimRoles.one17 (g := g) prof
          (rotate 0 (rotation .prefixed 1 (by decide) key)))
        (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
          (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
        true domain key 0 fallback (packet prog key fallback load)) := by
  have result := HayateCallSecurity.one17 d p steps q init (decision prog load verify)
    limit hq prof key cap fallback (packet prog key fallback load)
  refine bound _ _ _ _ _ _ _ _ _ _ _ fallback
    (HayatePublicStart.reads n prof key d steps init (decision prog load verify))
    (fun w i => HayatePublicTrace.count n prof key d w (init i) limit) ?_
  exact HayateProofOnly.inspected .prefixed _ _ _ _ _ _ _ _ _ _ d p steps q init
    (decision prog load verify)
    (by intro db fin le c z l ok; exact ok)
    (by intro db fin le c z l ok; exact ok) limit result

end
end FormalProof4FHE.HasteBoots.HayateProofProgram
