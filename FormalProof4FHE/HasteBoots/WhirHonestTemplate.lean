module
public import FormalProof4FHE.HasteBoots.WhirHonestLayout

@[expose] public section
/-! The row used for the final gate commitment only depends on the
registered auxiliary root. Parent-dependent lookup payloads fill
equations but do not change the multiplication gates. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTemplate
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
open WhirOtp (Memory)
open WhirPbsRelation (circuit)
open WhirHonestProver (rows)
open WhirGateBalance (balanced)
noncomputable section

variable (c : Case) (u : Digest) (p : Parent) (a b d : Memory)

def template := WhirMultiplicity.circuit
  (WhirGkrCircuit.spec (c.reg.template u).job.layout.plan)

theorem gates : (circuit c p).gates = (template c (root p)).gates := by
  simp only [circuit,WhirGkrCircuit.registered,WhirTerminalMachine.design,WhirLiftTerminal.jobs,
    WhirLiftTerminal.fill,WhirStageReader.stages,WhirStageReader.make,WhirStageAllocation.build,
    WhirStageAllocation.patch,WhirTerminalCircuit.built,WhirRootRegistration.packets,template,
    WhirMultiplicity.circuit,WhirGkrCircuit.spec,WhirAuxBuilder.install,WhirAuxBuilder.patchedGate,
    WhirGkrCircuit.full,WhirGkrCircuit.inner,WhirGkrCircuit.design,WhirTopCircuit.base,
    WhirTopCircuit.both]

def sources := WhirHonestMatrix.base (template c u) a b d

theorem balance {n m k : ℕ} (x y : WhirGateLayout.Circuit n m k) (h : x.gates = y.gates) :
    balanced x a = balanced y a := by
  funext i
  have mem : WhirPbsWord.memory x a = WhirPbsWord.memory y a := by
    funext j
    simp only [WhirPbsWord.memory,h]
  simp only [balanced,WhirGateBalance.correction,WhirGateLayout.book,mem,h]

theorem same : rows c p a b d = sources c (root p) a b d := by
  unfold rows sources WhirHonestMatrix.base
  rw [balance a _ _ (gates c p)]

end
end FormalProof4FHE.HasteBoots.WhirHonestTemplate
