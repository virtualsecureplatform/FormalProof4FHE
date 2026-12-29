module
public import FormalProof4FHE.HasteBoots.HayateBudgetEvents
public import FormalProof4FHE.HasteBoots.HayateProofSecurity

@[expose] public section
/-!
# PQ128 with the budget enforced on the retained requests

These theorems impose no bound on the number of local steps or
calls made by the original verifier within its public clock.
An overrun counts as acceptance outside the inspection.
-/
namespace FormalProof4FHE.HasteBoots.HayateBudgetSecurity

open HayateProofRecord (Bound bound)
open HayateBudgetEvents (enforce)
open HayateMetered (driver check)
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
    (extra : ℕ)

local notation "domain" => (Nat.le_trans (by decide : 34 ≤ 1830) limit)

include hq

theorem protocol16 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Fused u g) (Switching u h) prof u.rows16 u.gates) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (enforce prof extra (covered .fused u.limits.2.1 u.size
      (HayateClaimRoles.fused (g := g) prof u
        (rotate u.bits (rotation .fused u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.1 false
        (switch .fused u.bits (switching .fused u.gates u.size key)))
      false domain key u.bits fallback out)) (report fallback out) := by
  have h := HayateProofSecurity.protocol16 (driver d) p steps q
    (HayateMetered.init init) (check prof extra verify) limit hq prof key
    (HayateMetered.within n prof key d steps limit init extra verify) u fallback
    (out ∘ HayateMetered.drop)
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  refine HayateBudgetEvents.transfer prof extra verify _ _ (report fallback out) _ ?_ ?_
    d p steps q init key limit h.inspected
  · rintro a ⟨_|_|_|_,s⟩ b <;> rfl
  · intro a s j; rfl

theorem protocol17 (u : Batch)
    (fallback : Claim u.gates) (out : Packet (State S) (Prefixed u g) (Switching u h) prof u.rows17 u.gates) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (enforce prof extra (covered .prefixed u.limits.2.2 u.size
      (HayateClaimRoles.prefixed (g := g) prof u
        (rotate u.bits (rotation .prefixed u.gates u.size key)))
      (HayateClaimRoles.keys (g := h) prof u u.limits.2.2 true
        (switch .prefixed u.bits (switching .prefixed u.gates u.size key)))
      true domain key u.bits fallback out)) (report fallback out) := by
  have h := HayateProofSecurity.protocol17 (driver d) p steps q
    (HayateMetered.init init) (check prof extra verify) limit hq prof key
    (HayateMetered.within n prof key d steps limit init extra verify) u fallback
    (out ∘ HayateMetered.drop)
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  refine HayateBudgetEvents.transfer prof extra verify _ _ (report fallback out) _ ?_ ?_
    d p steps q init key limit h.inspected
  · rintro a ⟨_|_|_|_,s⟩ b <;> rfl
  · intro a s j; rfl

theorem one16
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (enforce prof extra (covered .fused (by decide) (by decide)
      (HayateClaimRoles.one16 (g := g) prof
        (rotate 0 (rotation .fused 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 162 ≤ 138*1024+192) false
        (switch .fused 0 (switching .fused 1 (by decide) key)))
      false domain key 0 fallback out)) (report fallback out) := by
  have h := HayateProofSecurity.one16 (driver d) p steps q
    (HayateMetered.init init) (check prof extra verify) limit hq prof key
    (HayateMetered.within n prof key d steps limit init extra verify) fallback
    (out ∘ HayateMetered.drop)
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  refine HayateBudgetEvents.transfer prof extra verify _ _ (report fallback out) _ ?_ ?_
    d p steps q init key limit h.inspected
  · rintro a ⟨_|_|_|_,s⟩ b <;> rfl
  · intro a s j; rfl

theorem one17
    (fallback : Claim 1) (out : Packet (State S) (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1) :
    Bound (verifier n prof d) (cost prof) steps p q (start prof key ∘ init) (finish verify)
      (enforce prof extra (covered .prefixed (by decide) (by decide)
      (HayateClaimRoles.one17 (g := g) prof
        (rotate 0 (rotation .prefixed 1 (by decide) key)))
      (HayateClaimRoles.oneKey (g := h) prof (by decide : 156 ≤ 138*1024+192) true
        (switch .prefixed 0 (switching .prefixed 1 (by decide) key)))
      true domain key 0 fallback out)) (report fallback out) := by
  have h := HayateProofSecurity.one17 (driver d) p steps q
    (HayateMetered.init init) (check prof extra verify) limit hq prof key
    (HayateMetered.within n prof key d steps limit init extra verify) fallback
    (out ∘ HayateMetered.drop)
  refine bound _ _ _ _ _ _ _ _ (fun w i =>
    HayatePublicTrace.count n prof key d w (init i) limit) _
    (HayatePublicStart.reads n prof key d steps init verify) ?_
  refine HayateBudgetEvents.transfer prof extra verify _ _ (report fallback out) _ ?_ ?_
    d p steps q init key limit h.inspected
  · rintro a ⟨_|_|_|_,s⟩ b <;> rfl
  · intro a s j; rfl

end
end FormalProof4FHE.HasteBoots.HayateBudgetSecurity
