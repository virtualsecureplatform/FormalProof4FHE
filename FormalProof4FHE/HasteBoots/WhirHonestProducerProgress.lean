module
public import FormalProof4FHE.HasteBoots.WhirHonestFirstTry
public import FormalProof4FHE.HasteBoots.WhirHonestGkrProgress

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestProducerProgress
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestFirstTry (Includes Clear allRows)
open WhirHonestProgress (Productive Enough request ret)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirDeltaParent (Parent child)
open WhirDeltaExecution (beginChild)
open WhirLookupLayout (rows)
open WhirHonestBranchProducer (produce)
open WhirHonestTerminalWriter (suffix)
open WhirHonestLoop (Run)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
noncomputable section

variable {w : World} {log : List Observation} {pr : Digest} {fuel attempts : ℕ}
    {pool : Pool} (positive : 0 < fuel) (enough : Enough pr fuel w log)
    (tries : 0 < attempts) (zero : [] ∈ pool) (clear : Clear pool pr w log)
    {s : Setup} {n m r : ℕ}

private theorem child_ok (p : Parent) : Productive w log (beginChild pr p) := by
  intro _
  refine ⟨child pr p w,?_⟩
  rw [beginChild,OracleProgram.run_bind,ObservationReplay.run_bind]
  exact WhirDeltaParent.actual pr p w

include positive enough tries zero clear

theorem branch (inc : Includes pool (rows s.keys))
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (d : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message d) :
    Productive w log (produce pr fuel attempts p c a x f d msg) := by
  have ready : Productive w log
      (WhirHonestDeltaSampler.generate pr fuel attempts p c a x f (suffix a x d msg)) := by
    unfold WhirHonestDeltaSampler.generate
    apply WhirHonestProgress.seq
    · unfold WhirHonestLookupSampler.prepare
      apply WhirHonestProgress.seq (child_ok _)
      intro t _
      apply WhirHonestProgress.seq (allRows pool positive enough tries zero clear _ _ inc _)
      exact fun _ _ => WhirHonestGkrProgress.generate positive enough _ _ _ _ _
    · intro mid _
      apply WhirHonestProgress.seq (request positive enough _ _)
      exact fun _ _ => ret _
  unfold produce
  apply WhirHonestProgress.seq ready
  rintro ⟨b,z⟩ h
  have run : Run w (WhirHonestDeltaSampler.generate pr fuel attempts p c a x f
      (suffix a x d msg)) (b,z) _ := Prod.ext h.1 rfl
  obtain ⟨v,eq⟩ := WhirHonestLookupReplay.weights pr fuel attempts p c a x f _ run
  dsimp only
  rw [eq]
  exact WhirHonestProgress.seq (ret v) fun _ _ => ret _

variable {t : Setup} {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

theorem both (left : Includes pool (rows s.keys)) (right : Includes pool (rows t.keys))
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m) :
    Productive w log (WhirHonestProducerPair.generate pr fuel attempts a u h v b d) := by
  unfold WhirHonestProducerPair.generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply WhirHonestProgress.seq (branch positive enough tries zero clear left _ _ _ _ _ _ _)
  intro out _
  apply WhirHonestProgress.seq (branch positive enough tries zero clear right _ _ _ _ _ _ _)
  exact fun _ _ => ret _

end
end FormalProof4FHE.HasteBoots.WhirHonestProducerProgress
