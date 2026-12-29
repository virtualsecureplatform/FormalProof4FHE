module
public import FormalProof4FHE.HasteBoots.HayateQueryPq128

@[expose] public section
/-!
# Concrete soundness for the ordinary byte verifier

Retain the query-dependent bound through the streaming reduction.
Only the accepting paths have to stay within the verifier call
budget. The success event includes every incorrect ciphertext
or handoff and every failure of canonical trace recovery.
-/
namespace FormalProof4FHE.HasteBoots.HayateConcrete

open HayateByteDomain (D X)
open HayateXofReader (Verifier short)
open HayateFinitePath (probability_eq)
open HayateQueryRefinement (lifted)
open HayateQueryPq128 (tracked)
open HayateHalting (Fits batch single)
open HayateExecution (bill)
open HayateObserved (check)
open HayateConformance (Conforms)
open HayateFiniteRead (Finishes)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateObserved (Packet)
open HayateFull (probability)
open HayateSecurity (fails)
open HayateQueryCosts (combined)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateQueryEvents (Within)
open HayateFullSecurity (Refines fixed)
open HayateRole (Role)
open HayateRolePrefix (Seen)
open HayateStage (mainBill keyBill)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateNamed (Schema)
open HayateRoleHistory (Names)
open HayateTranscriptCheck (Collection uniform accepted)
open HayateFull (Integrity)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


def error (proverCalls verifierCalls : ℕ) : ℝ :=
  combined (2*(proverCalls + verifierCalls))

theorem monotone {p p' v v' : ℕ} (hp : p ≤ p') (hv : v ≤ v') :
    error p v ≤ error p' v' :=
  HayateQueryCosts.increasing (Nat.mul_le_mul_left 2 (Nat.add_le_add hp hv))

theorem pq128Limit {p v : ℕ} (hp : p ≤ 2^64) (hv : v ≤ 2^40) :
    error p v ≤ 1/2^131 :=
  HayateQueryCosts.large (Nat.mul_le_mul_left 2 (Nat.add_le_add hp hv))

section
variable {m k r : ℕ} {S G P P' : Type} {prof : Protocol16BlowupProfile}
variable {X Y X' Y' : Type} {g j n g' j' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role r 18 g j n (mainBill r) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' j' n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Seen v} {u' : Seen w}
    (size : r ≤ 138*1024+192) (small : k ≤ 1024)
    (rot : Schema cert u (HayateStagePrefix.main prof r))
    (sw : Schema cert' u' (HayateStagePrefix.key prof small))
    (a : Names m S (bill v)) (b : Names m S (bill w))
    (c : Collection m S G P P' prof r k)

    (out : Packet S P P' prof r k)
    {B : Type}
    (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (HayateByteDomain.X m) B → S) (verify : S → Prop)


variable [Fintype B] [DecidableEq B] {l : ℕ}
    (p : Circuit m l B) (q calls : ℕ) (domain : 34 ≤ m)
    (hq : q ≤ 2^64) (hc : calls ≤ 2^40)
    (hr : Fits (bill v)) (hs : Fits (bill w))

include domain hq hc hr hs

theorem clock (ok : Refines size small rot sw a b c out verifier calls init verify) :
    probability verifier calls p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  apply HayateFull.bound _ _ _ _ _ _ _ _ ok.1
  intro world p'
  have covered := fixed size small rot sw a b c out verifier calls init verify ok world
  have sound := HayateRefinement.sound size small rot sw a b c out (short verifier world)
    calls init domain hc hr hs p' q hq
  rw [HayateMeasured.unobserved]
  refine (HayateMeasured.mono _ _ _ _ _ ?_).trans (sound.2.1.trans sound.2.2.1)
  intro y i h
  obtain ⟨accept,eq⟩ := HayateRefinement.covers size small rot sw a b c out
    (short verifier world) calls init verify hc covered y i h.1
  exact ⟨accept,eq.symm ▸ h.2⟩

theorem callsBound (cap : Within verifier steps calls init verify)
    (ok : Refines size small rot sw a b c out verifier steps init verify) :
    probability verifier steps p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  rw [← HayateQueryEvents.event verifier steps calls verify p q init cap]
  exact clock _ _ _ _ _ _ _ _ _ _ _ p q calls domain hq hc hr hs
    (lifted size small rot sw a b c out verifier steps init verify calls cap ok)

end

variable {n g h l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit n l B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (calls : ℕ) (hc : calls ≤ 2^40)
    (cap : Within v steps calls init verify)
    (prof : Protocol16BlowupProfile)
include domain hq hc cap

theorem protocol16 (u : Batch)
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (ok : Conforms u.limits.2.1 u.size (fused prof u) (switching prof u)
      domain out v steps init verify) :
    probability v steps p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  rw [← probability_eq v steps verify p q init]
  exact callsBound _ _ _ _ _ _ _ _ _ _ _ _ p q calls domain hq hc (batch u).1 (batch u).2.2
    (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem protocol17 (u : Batch)
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (ok : Conforms u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      domain out v steps init verify) :
    probability v steps p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  rw [← probability_eq v steps verify p q init]
  exact callsBound _ _ _ _ _ _ _ _ _ _ _ _ p q calls domain hq hc (batch u).2.1 (batch u).2.2
    (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem one16
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (ok : Conforms (by decide) (by decide) (single16 prof) (singleKey prof)
      domain out v steps init verify) :
    probability v steps p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  rw [← probability_eq v steps verify p q init]
  exact callsBound _ _ _ _ _ _ _ _ _ _ _ _ p q calls domain hq hc single.1 single.2.2
    (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

theorem one17
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (ok : Conforms (by decide) (by decide) (single17 prof) (singleKey prof)
      domain out v steps init verify) :
    probability v steps p q init verify (fun s => (out s).1) fails ≤ error q calls := by
  rw [← probability_eq v steps verify p q init]
  exact callsBound _ _ _ _ _ _ _ _ _ _ _ _ p q calls domain hq hc single.2.1 single.2.2
    (tracked v steps init verify cap) (HayateConformance.refines _ _ _ _ _ _ _ _ _ _ ok)

omit domain hq hc cap in
theorem sameFailure (claim : S → HayateCircuit.Claim g) :
    probability v steps p q init verify claim (fun c => HayateExtractor.recover c = none) =
      probability v steps p q init verify claim fails := by
  have h : (fun c : HayateCircuit.Claim g => HayateExtractor.recover c = none) = fails := by
    funext c
    exact propext (HayateExtractor.failure c)
  rw [h]

omit domain hq hc cap in
theorem sampleBudgets :
    error (2^48) (2^40) ≤ 1/2^157 ∧
    error (2^56) (2^40) ≤ 1/2^147 ∧
    error (2^60) (2^40) ≤ 1/2^139 := by
  norm_num [error,combined,HayateQueryCosts.role,HayateQueryCosts.mult,
    HayateQueryCosts.cap,HayateQueryCosts.stop,HayateConsistency.overhead]

end
end FormalProof4FHE.HasteBoots.HayateConcrete
