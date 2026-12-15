module
public import FormalProof4FHE.HasteBoots.WhirHonestLookupCost
public import FormalProof4FHE.HasteBoots.WhirHonestProducerRisk

@[expose] public section
/-! Full observation budget for lookup production. Failed branches and
unsuccessful guarded runs are included in the probability estimate. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProducerCost
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open NativeBabyBearLookupLogBudget (Entries)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirHonestLookupCost (draws child tables gkr)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestBranchProducer (produce)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
open WhirHonestProducerPair (generate)
open WhirHonestGuardedProducer (checked)
open WhirHonestProducerRisk (pool bounded)
open WhirHonestScalarLoss (loss)
open WhirHonestRetryRisk (risk)
open WhirHonestLoop (Run)
noncomputable section

variable (pr : Digest) (fuel attempts : ℕ) (w : World)

def cap (s : Setup) :=
  7 + (WhirLookupLayout.count s.keys * (1+attempts) + 3 +
    draws (s := s) (List.finRange s.layers)) * (fuel+3)

variable {s t : Setup} {n m r : ℕ}

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Entries (produce pr fuel attempts p c a x f data msg) w (cap fuel attempts s) := by
  let groups := WhirLookupLayout.count s.keys
  let layers := draws (s := s) (List.finRange s.layers)
  let d := fuel+3
  rw [show cap fuel attempts s =
      ((7+(groups*(d+attempts*d)+(2+layers)*d))+(d+0))+(0+0) by
        unfold cap groups layers d
        ring]
  unfold produce
  apply seqCost w
  · unfold WhirHonestDeltaSampler.generate
    apply seqCost w
    · unfold WhirHonestLookupSampler.prepare
      apply seqCost w (child _ _ _)
      intro u
      apply seqCost w (tables _ _ _ _ _ _ _)
      exact fun _ => gkr _ _ _ _ _ _ _ _
    · intro mid
      apply seqCost w (scalarCost _ _ _ _ _)
      exact fun _ => Entries.pure _ _ _
  · intro out
    apply seqCost w (Entries.pure _ _ _)
    exact fun _ => Entries.pure _ _ _

def budget (s t : Setup) := cap fuel attempts s + cap fuel attempts t

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem pair :
    Entries (generate pr fuel attempts a u h v b d) w (budget fuel attempts s t) := by
  unfold budget generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply seqCost w (branch _ _ _ _ _ _ _ _ _ _ _)
  intro first
  apply seqCost (v := 0) w (branch _ _ _ _ _ _ _ _ _ _ _)
  exact fun _ => Entries.pure _ _ _

theorem failure (positive : 0 < fuel) (tries : 0 < attempts) :
    let q := budget fuel attempts s t
    law {world | ¬ ∃ out obs, Run world (checked pr fuel attempts a u h v b d) out obs} ≤
      risk q 1 (pool u).card + (q : ENNReal) * loss fuel := by
  intro q
  refine (measure_mono ?_).trans (bounded u pr q attempts fuel a h v b d positive tries)
  exact fun world no => ⟨pair pr fuel attempts (WhirSharedMachine.shared world) a u h v b d,no⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestProducerCost
