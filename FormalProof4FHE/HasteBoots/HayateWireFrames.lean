module
public import FormalProof4FHE.HasteBoots.HayateWireSelectors

@[expose] public section
/-!
# Reading a pair of public frames with causal wire references

The public statement may contain only sums. Resolve the references
first, compare the frames, then recover the exact trace for the
selected input pairs.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireFrames

open HayateWireSelectors (Program)
open HayateStatementWords (C Cipher Key handoff)
open HayateLocations (Version)
open HayateParentBytes (Primary Secondary)
open HayateFrameCheck (GateIO)
open HayatePayload (collect collected)
open HayateTransform (Pair)
open HayatePublicClaim (normal recorded validated repeated recovered)
open HayateCircuit (Claim)
open HayateExtractor (recover)
open HayateSecurity (fails)
set_option maxHeartbeats 1550000
set_option maxRecDepth 23500

variable {i k o : ℕ} {v : Version} (p : Program i k o) (wire : Fin k → Cipher)
    (x : Primary v k) (y : Secondary v k)

def accept :=
  p.check wire && match collect (p.reference wire) with
    | some ref => HayateFrameCheck.accept x y ref
    | none => false

theorem checked (h : p.Valid) (key : Key) (a : Fin k → Pair) :
    let sub := p.submit h key wire a
    let c := sub.batch
    accept p wire x y = true ↔ sub.matched ∧
      HayateFrameCheck.accept x y (fun g => (c.statement.inputs g,c.outputs g)) = true := by
  intro sub c
  have eq : collect (p.reference wire) = some (fun g => (c.statement.inputs g,c.outputs g)) :=
    (collected ..).mpr (p.resolved h key wire a)
  rw [accept,eq,Bool.and_eq_true,p.matched key wire a]
  exact ⟨fun r => ⟨r.1.choose_spec,r.2⟩,fun r => ⟨⟨h,r.1⟩,r.2⟩⟩

def transfers (x : Primary v k) := fun g => handoff (x.2.2.2.2.2.2 g)

theorem accepted (key : Key) :
    accept p wire x y = true ↔ ∃ h : p.Valid,
      let sub := p.submit h key wire (transfers x)
      sub.matched ∧ validated x ∧ repeated x y ∧ recorded key x = normal v sub.batch := by
  have exactFor (h : p.Valid) :
      let sub := p.submit h key wire (transfers x)
      accept p wire x y = true ↔
        sub.matched ∧ validated x ∧ repeated x y ∧ recorded key x = normal v sub.batch := by
    intro sub
    have c := checked p wire x y h key (transfers x)
    dsimp only at c
    rw [c]
    rw [HayateFrameCheck.claim x y sub.batch rfl (fun _ => rfl)]
    exact ⟨fun ⟨m,a,b,c⟩ => ⟨m,a,b,HayatePublicClaim.sent key x sub.batch c⟩,
      fun ⟨m,a,b,c⟩ => ⟨m,a,b,(HayateStatementMatch.exact_match key x sub.batch a).mp c⟩⟩
  constructor
  · intro ok
    have chk := ok
    rw [accept,Bool.and_eq_true] at chk
    obtain ⟨h,_⟩ := (p.matched key wire (transfers x)).mp chk.1
    exact ⟨h,(exactFor h).mp ok⟩
  exact fun ⟨h,u⟩ => (exactFor h).mpr u

theorem exactTrace (key : Key) (ok : accept p wire x y = true) (c : Claim k)
    (eq : recorded key x = normal v c) :
    ∃ h : p.Valid, let sub := p.submit h key wire (transfers x)
      sub.matched ∧ recover c = recover sub.batch ∧ (sub.breach → fails c) := by
  obtain ⟨h,m,_,_,e⟩ := (accepted p wire x y key).mp ok
  let sub := p.submit h key wire (transfers x)
  have same : recover c = recover sub.batch := by
    rw [← recovered v c,← recovered v sub.batch,← eq,e]
  refine ⟨h,m,same,?_⟩
  intro bad
  rw [← HayateExtractor.failure,same,HayateExtractor.failure]
  exact sub.breach_failure m bad

end FormalProof4FHE.HasteBoots.HayateWireFrames
