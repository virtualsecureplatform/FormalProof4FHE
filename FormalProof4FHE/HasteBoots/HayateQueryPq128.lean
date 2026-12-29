module
public import FormalProof4FHE.HasteBoots.HayateQueryRefinement
public import FormalProof4FHE.HasteBoots.HayateConformance

@[expose] public section
/-!
# PQ128 with a bound on calls in accepting executions

The two bounds concern acceptance with an incorrect statement
and acceptance with no recoverable canonical trace. They use
the original verifier state and its uninstrumented decision.
The bound counts repeated requests and excludes all local steps.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryPq128

open HayateByteDomain (D X)
open HayateXofReader (Verifier)
open HayateConformance (Conforms)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateObserved (Packet)
open HayateFull (Integrity)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateQueryEvents (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

theorem tracked {m n : ℕ} {S Z : Type} (v : Verifier n S) (steps : ℕ)
    (init : Z → S) (verify : S → Prop) (h : Within v steps m init verify) :
    Within (HayateCalls.track v) steps m (fun z => (init z,[])) (fun s => verify s.1) := by
  intro world input ok
  rw [HayateCalls.actual] at ok
  rw [HayateQueryLog.count,HayateQueryLog.tracked]
  exact h world input ok

theorem captured {m n : ℕ} {S Z : Type} (v : Verifier n S) (steps : ℕ)
    (init : Z → S) (verify : S → Prop) (h : Within v steps m init verify)
    (accept : HayateArchive.State n S → Prop) (sub : ∀ z, accept z → verify z.1) :
    Within (HayateArchive.capture v) steps m (HayateArchive.boot init) accept := by
  intro world input ok
  have pass := sub (HayateArchive.result v world (init input) steps) ok
  rw [HayateArchive.value] at pass
  rw [HayateQueryLog.count,HayateArchive.boot,HayateQueryLog.captured]
  exact h world input pass

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : Within v steps (2^40) init verify)
    (prof : Protocol16BlowupProfile)
include domain hq cap

theorem protocol16 (u : Batch)
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (ok : Conforms u.limits.2.1 u.size (fused prof u) (switching prof u)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateQueryEvents.transfer _ steps (2^40) _ p q _ (tracked v steps init verify cap)
      (fun s => (out s.1).1) <|
    HayateFullSecurity.protocol16 _ p (2^40) q _ _ domain hq le_rfl prof u
      _ _ _ _ (HayateQueryRefinement.lifted _ _ _ _ _ _ _ _ _ _ _ _ _
        (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok))

theorem protocol17 (u : Batch)
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (ok : Conforms u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateQueryEvents.transfer _ steps (2^40) _ p q _ (tracked v steps init verify cap)
      (fun s => (out s.1).1) <|
    HayateFullSecurity.protocol17 _ p (2^40) q _ _ domain hq le_rfl prof u
      _ _ _ _ (HayateQueryRefinement.lifted _ _ _ _ _ _ _ _ _ _ _ _ _
        (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok))

theorem one16
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (ok : Conforms (by decide) (by decide) (single16 prof) (singleKey prof)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateQueryEvents.transfer _ steps (2^40) _ p q _ (tracked v steps init verify cap)
      (fun s => (out s.1).1) <|
    HayateFullSecurity.one16 _ p (2^40) q _ _ domain hq le_rfl prof
      _ _ _ _ (HayateQueryRefinement.lifted _ _ _ _ _ _ _ _ _ _ _ _ _
        (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok))

theorem one17
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (ok : Conforms (by decide) (by decide) (single17 prof) (singleKey prof)
      domain out v steps init verify) :
    Integrity v steps p q init verify (fun s => (out s).1) :=
  HayateFinitePath.remove v steps verify p q init _ <|
    HayateQueryEvents.transfer _ steps (2^40) _ p q _ (tracked v steps init verify cap)
      (fun s => (out s.1).1) <|
    HayateFullSecurity.one17 _ p (2^40) q _ _ domain hq le_rfl prof
      _ _ _ _ (HayateQueryRefinement.lifted _ _ _ _ _ _ _ _ _ _ _ _ _
        (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok))

end
end FormalProof4FHE.HasteBoots.HayateQueryPq128
