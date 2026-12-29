module
public import FormalProof4FHE.HasteBoots.HayateRefinement

@[expose] public section
/-!
# Both native layouts under the history criterion

The four statements specialize the same transfer argument to
the corresponding circuits, sparse openings, dimensions and
phase projections. The probability is over the byte world and
the measured output of the quantum prover.
-/
namespace FormalProof4FHE.HasteBoots.HayateByteSecurity

open HayateByteDomain (D X)
open HayateByteCalls (Verifier)
open HayateClean (Work)
open HayateReversible (Circuit)
open HayateRoleHistory (Names)
open HayateObserved (Packet)
open HayateTranscriptCheck (Collection)
open HayateRefinement (Refines)
open HayateMeasured (ordinary)
open HayateHalting (batch single)
open HayateNative (Batch Fused Prefixed Switching)
open HayateSchemas (fused prefixed switching single16 single17 singleKey)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateExtractor (recover)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

variable {n g h : ℕ} {S G B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (p : Circuit (D n) (X n) B) (steps q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)

def Integrity {k : ℕ} (claim : S → Claim k) :=
  ordinary v steps p q init (fun s => verify s ∧ fails (claim s)) ≤ 1/2^131 ∧
  ordinary v steps p q init (fun s => verify s ∧ recover (claim s) = none) ≤ 1/2^131

variable (domain : 34 ≤ n) (hq : q ≤ 2^64) (cap : steps ≤ 2^40)
    (prof : Protocol16BlowupProfile)
include domain hq cap

theorem protocol16 (u : Batch)
    (a : Names n S (HayateSchedule.fused u.gates u.bits u.rows16))
    (b : Names n S (HayateSchedule.switching u.gates u.bits))
    (c : Collection n S G (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (out : Packet S (Fused u g) (Switching u h) prof u.rows16 u.gates)
    (ok : Refines u.limits.2.1 u.size (fused prof u) (switching prof u)
      a b c out v steps init verify) :
    Integrity v p steps q init verify (fun s => (out s).1) :=
  ⟨HayateRefinement.verification _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    (batch u).1 (batch u).2.2 p q hq ok,
   HayateRefinement.recovery _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    (batch u).1 (batch u).2.2 p q hq ok⟩

theorem protocol17 (u : Batch)
    (a : Names n S (HayateSchedule.prefixed u.bits u.rows17))
    (b : Names n S (HayateSchedule.switching u.gates u.bits))
    (c : Collection n S G (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (out : Packet S (Prefixed u g) (Switching u h) prof u.rows17 u.gates)
    (ok : Refines u.limits.2.2 u.size (prefixed prof u) (switching prof u)
      a b c out v steps init verify) :
    Integrity v p steps q init verify (fun s => (out s).1) :=
  ⟨HayateRefinement.verification _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    (batch u).2.1 (batch u).2.2 p q hq ok,
   HayateRefinement.recovery _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    (batch u).2.1 (batch u).2.2 p q hq ok⟩

theorem one16
    (a : Names n S HayateSingle.f16)
    (b : Names n S HayateSingle.ks)
    (c : Collection n S G (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (out : Packet S (HayateSingle.Fused g) (HayateSingle.Switching h) prof 162 1)
    (ok : Refines (by decide) (by decide) (single16 prof) (singleKey prof)
      a b c out v steps init verify) :
    Integrity v p steps q init verify (fun s => (out s).1) :=
  ⟨HayateRefinement.verification _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    single.1 single.2.2 p q hq ok,
   HayateRefinement.recovery _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    single.1 single.2.2 p q hq ok⟩

theorem one17
    (a : Names n S HayateSingle.f17)
    (b : Names n S HayateSingle.ks)
    (c : Collection n S G (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (out : Packet S (HayateSingle.Prefixed g) (HayateSingle.Switching h) prof 156 1)
    (ok : Refines (by decide) (by decide) (single17 prof) (singleKey prof)
      a b c out v steps init verify) :
    Integrity v p steps q init verify (fun s => (out s).1) :=
  ⟨HayateRefinement.verification _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    single.2.1 single.2.2 p q hq ok,
   HayateRefinement.recovery _ _ _ _ _ _ _ _ _ _ _ _ domain cap
    single.2.1 single.2.2 p q hq ok⟩

end
end FormalProof4FHE.HasteBoots.HayateByteSecurity
