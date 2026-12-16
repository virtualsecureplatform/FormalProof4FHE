module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
public import FormalProof4FHE.HasteBoots.WhirHonestProducerCost
import all Init.Data.String.Defs

@[expose] public section
/-! Separation from nonce trials along all lookup and stage sampling paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceSampler
open WhirHonestNonceScope (Guarded seq blank child)
open WhirStageExecution (coefficients)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRetry (retry Rows challenges)
open WhirLookupWeights (Table)
open WhirHonestLoop (Frames draw)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestGkrSweep (sweep)
open WhirHonestBranchProducer (produce)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
open WhirHonestProducerPair (generate)
noncomputable section

variable (pr : Digest) (fuel attempts : ℕ)

section
variable {len : ℕ}

theorem retries (t : Table len) (attempts : ℕ) (pre : Input) :
    Guarded (retry pr fuel t attempts pre) := by
  induction attempts generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [retry]
    refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
    · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
      decide +kernel
    intro z
    split
    · exact blank _
    · exact ih _

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Guarded (challenges pr fuel attempts n rs pre) := by
  induction n generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [challenges]
    refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
    · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
      decide +kernel
    intro y
    apply seq (retries _ _ _ _ _)
    intro z
    apply seq (ih _ _)
    exact fun _ => blank _

theorem series (tag : Input) (allowed : WhirHonestScalarFrame.allowed tag) (n : ℕ) (frames : Frames n) (pre : Input) :
    Guarded (draw pr fuel tag n frames pre) := by
  induction n generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [draw]
    apply seq (WhirHonestNonceScope.guardedDraw _ _ _ _ allowed)
    intro x
    apply seq (ih _ _)
    exact fun _ => blank _

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) :
    Guarded (WhirHonestGkrLayer.generate pr fuel c a x f j pre) := by
  unfold WhirHonestGkrLayer.generate
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro alpha
  refine seq (series _ _ _ ?_ _ _ _) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro t
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  exact fun _ => blank _

theorem layers (js : List (Index s)) (pre : Input) :
    Guarded (sweep pr fuel a x f js c pre) := by
  induction js generalizing c pre with
  | nil => exact blank _
  | cons j js ih =>
    rw [sweep]
    apply seq (layer _ _ _ _ _ _ _ _)
    exact fun _ => ih _ _

theorem gkr (pre : Input) :
    Guarded (WhirHonestGkrSampler.generate pr fuel c a x f pre) := by
  unfold WhirHonestGkrSampler.generate
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro first
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  exact fun _ => layers _ _ _ _ _ _ _ _

end

section
variable {s t : Setup} {n m r : ℕ}

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Guarded (produce pr fuel attempts p c a x f data msg) := by
  unfold produce
  apply seq
  · unfold WhirHonestDeltaSampler.generate
    apply seq
    · unfold WhirHonestLookupSampler.prepare
      apply seq (child _ _)
      intro u
      apply seq (tables _ _ _ _ _ _)
      exact fun _ => gkr _ _ _ _ _ _ _
    · intro mid
      refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
      · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
        decide +kernel
      exact fun _ => blank _
  · intro out
    apply seq (blank _)
    exact fun _ => blank _

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem producer :
    Guarded (generate pr fuel attempts a u h v b d) := by
  unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply seq (branch _ _ _ _ _ _ _ _ _ _)
  intro first
  apply seq (branch _ _ _ _ _ _ _ _ _ _)
  exact fun _ => blank _

end

private theorem coeff (r : ℕ) (pre : Input) :
    Guarded (coefficients pr fuel r pre) := by
  induction r generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [coefficients]
    refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
    · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
      decide +kernel
    intro x
    apply seq (ih x.1)
    exact fun _ => blank _

theorem stage {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : WhirHonestStageSampler.Plan cfg) :
    Guarded (WhirHonestStageSampler.generate cfg pr fuel a s) := by
  unfold WhirHonestStageSampler.generate
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro
  apply seq (coeff _ _ _ _)
  intro
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro
  refine seq (WhirHonestNonceScope.guardedDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  exact fun _ => blank _

variable {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : Memory)
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

theorem package :
    Guarded (WhirHonestPackageSampler.generate pr fuel a x) := by
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply seq
  · apply seq (stage _ _ _ _ _)
    intro
    apply seq (stage _ _ _ _ _)
    exact fun _ => blank _
  · exact fun _ => blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceSampler
