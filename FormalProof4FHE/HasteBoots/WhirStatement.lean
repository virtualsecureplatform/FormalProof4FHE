module
public import FormalProof4FHE.HasteBoots.WhirMinerAudit

@[expose] public section
/-! Project recovery to a relation on public case data and the accepted
output. Neither the response function nor a recovery algorithm occurs
in the relation. The verifier retains the column checks. -/
namespace FormalProof4FHE.HasteBoots.WhirStatement
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (run)
open WhirLogSelection (Case)
open WhirSharedMachine (shared)
open WhirForkExecution (Check)
open WhirStageReader (Spec Branch lift pre read stages)
open WhirStageWire (place unmasked)
open WhirJointBatch (Measured)
open WhirJointWeights (compress)
open WhirLiftPhysical (tables)
open WhirJointSource (physical)
open WhirGkrTree (Identity)
open WhirOtp (Memory)
open WhirRootRegistration (packets)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered Verified)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open scoped Classical
noncomputable section

def measured {s : WhirLookupRegistration.Setup} {n m r : ℕ}
    {chain : WhirGkrLayout.Chain s n m} {data : WhirGkrTerminal.Data s}
    {cfg : Spec data.shape.extra r} (b : Branch chain data cfg)
    (pr : NativeRootMessage.Digest) (a aux : Memory) :=
  let d := read cfg pr (pre cfg b.payload)
  let pos := place (cfg.book.parts cfg.j) b.reg b.payload.values
  ∃ vals tails, Measured 18 (compress d.pkt.weights d.beta) d.alpha
    (unmasked { d with mem := a }) vals tails ∧
    Identity chain data (tables chain data (lift b) (physical chain data (lift b) pos vals)) a aux

def holds (c : Case) (a : Parent) (o : Output c.k) : Prop :=
  let _ := c.nz
  let pkg := packets c.reg a
  let st := stages c.l c.z (packets c.reg)
  let plan := design (jobs st) a
  let circuit := WhirMultiplicity.circuit (registered (design (jobs st)) a)
  ∃ base : Fin 4 → Memory,
    ((WhirGateLayout.terminal circuit (WhirGateLoop.result o.batch)).bind (base 0) (base 3)).Consistent ∧
    (∀ j, (circuit.equations j).value (base 0) (base 3) = 0) ∧
    WhirGateCubic.Correct circuit (base 0) (base 3) ∧
    Verified plan (base 0) (base 1) (base 2) ∧
    measured pkg.left c.d (base 0) (base 1) ∧ measured pkg.right c.d (base 0) (base 2)

def verifier (c : Case) : Check (WhirForkVerifier.Result c.k) :=
  let _ := c.nz
  if WhirGuardedWitness.check c.l c.z c.budget c.n then
    WhirInputAudit.verifier c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  else .pure none

theorem accepted (c : Case) (w : World) (a : Parent) (p : Wire c.k) (o : Output c.k) :
    (run (verifier c) (shared w)).run.1 = some (a,p,o) ↔
    (run (c.withMode true).verifier (shared w)).run.1 = some (a,p,o) := by
  let _ := c.nz
  refine Iff.trans ?_ (WhirJointWitness.accepted c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w a p o).symm
  unfold verifier
  by_cases h : WhirGuardedWitness.check c.l c.z c.budget c.n = true
  · rw [ite_eq_left h,and_iff_right h]
    rfl
  · simp [h,run]

theorem sound (c : Case) (w : World) (a : Parent) (p : Wire c.k) (o : Output c.k)
    (cert : (c.withMode true).Certified w)
    (yes : (run (verifier c) (shared w)).run.1 = some (a,p,o)) : holds c a o := by
  let _ := c.nz
  have hit := (accepted c w a p o).mp yes
  simp only [Case.Certified,Case.withMode,↓reduceIte] at cert
  obtain ⟨data,_,all⟩ := cert a p o hit
  have truth := (OracleProgram.run_replay (c.withMode true).verifier).truthful (shared w)
  obtain ⟨⟨_,_,_,e,_,_,terminal,zero,correct,_,_,verified,_,_,_,_,_,left,right⟩,_⟩ :=
    (all w truth).2
  obtain ⟨_,_,_,_,hl⟩ := left
  obtain ⟨_,_,_,_,hr⟩ := right
  exact ⟨e.base,terminal,zero,correct,verified,hl,hr⟩

def violation (c : Case) : Set World := {w | ∃ a p o,
  (run (verifier c) (shared w)).run.1 = some (a,p,o) ∧ ¬ holds c a o}

theorem subset (c : Case) : violation c ⊆ WhirCompactSelection.event c := by
  rintro w ⟨a,p,o,yes,no⟩
  exact (WhirCertificateEvent.wrappers c w).mp ⟨true,fun h => no (sound c w a p o h yes)⟩

theorem risk (c : Case) : law (violation c) ≤ 1 / 2^80 :=
  (measure_mono (subset c)).trans (Case.risk (c.withMode true))

theorem calls (c : Case) (w : World) :
    (run (verifier c) (shared w)).run.2.length ≤ 2*c.budget := by
  let _ := c.nz
  unfold verifier
  split
  · exact WhirInputAudit.calls c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc w
  · exact Nat.zero_le _

end
end FormalProof4FHE.HasteBoots.WhirStatement
