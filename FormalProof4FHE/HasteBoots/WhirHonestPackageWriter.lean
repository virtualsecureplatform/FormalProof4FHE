module
public import FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan
public import FormalProof4FHE.HasteBoots.WhirHonestBatch

@[expose] public section
/-! Populate a two-branch package, including the multiplicity claims
and the layer wires. Keep placement and terminal encoding choices. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPackageWriter
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch Package)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestArithmetic (words)
open WhirHonestRebind (data branch)
open WhirTerminalWire (Message)
noncomputable section

variable {s t : Setup} {n m k r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (a : Memory)

def terminal (b : Branch c d cfg) (x : Plan s r) (f : Flags s) (msg : Message d) :
    Message (data a b x f) where
  registry := ⟨msg.registry.length,msg.registry.bounded,msg.registry.used⟩
  bits := msg.bits
  layers j :=
    let layer := (write c a x f).layers j
    ⟨fun i => WhirHonestBatch.pack (layer.poly i),layer.children⟩

theorem wires (b : Branch c d cfg) (x : Plan s r) (f : Flags s) (msg : Message d)
    (j : WhirGkrLayout.Index s) :
    let w := (terminal a b x f msg).layers j
    let l := (write c a x f).layers j
    w.children = l.children ∧ ∀ i, WhirGateWire.values (w.poly i) = l.poly i :=
  ⟨rfl,fun _ => WhirHonestBatch.unpack _⟩

structure Choices (s t : Setup) where
  left : Flags s
  right : Flags t
  claims : Fin 2 → Fin 4 → Bool

def canonical (s t : Setup) : Choices s t :=
  ⟨WhirHonestChainWriter.canonical s,WhirHonestChainWriter.canonical t,fun _ _ => false⟩

variable {pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pkg : Package l z s t n m k) (x : Plan s rl) (y : Plan t rr) (f : Choices s t)

def chains : WhirGkrCircuit.Plan s t n m k :=
  let old := pkg.job.layout.plan
  { old with left := write old.left a x f.left
             right := write old.right a y f.right }

def plan : WhirGkrCircuit.Plan s t n m k :=
  let p := chains a pkg x y f
  {p with claims := words a p f.claims}

theorem claims :
    (plan a pkg x y f).claims = words a (plan a pkg x y f) f.claims := rfl

def job : WhirTerminalMachine.Job s t n m k where
  layout := ⟨plan a pkg x y f,
    ⟨data a pkg.left x f.left,pkg.job.layout.left.endAt⟩,
    ⟨data a pkg.right y f.right,pkg.job.layout.right.endAt⟩⟩
  left := terminal a pkg.left x f.left pkg.job.left
  right := terminal a pkg.right y f.right pkg.job.right

def build : Package l z s t n m k where
  job := job a pkg x y f
  space := ⟨pkg.space.left,pkg.space.right,pkg.space.leftStart,pkg.space.rightStart,
    pkg.space.leftEnd,pkg.space.rightEnd⟩
  leftWidth := pkg.leftWidth
  rightWidth := pkg.rightWidth
  left := branch a pkg.left x f.left
  right := branch a pkg.right y f.right

theorem payloads :
    (build a pkg x y f).left.payload = pkg.left.payload ∧
    (build a pkg x y f).right.payload = pkg.right.payload :=
  ⟨WhirHonestRebind.payload _ _ _ _,WhirHonestRebind.payload _ _ _ _⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPackageWriter
