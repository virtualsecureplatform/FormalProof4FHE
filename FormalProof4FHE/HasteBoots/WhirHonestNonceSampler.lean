module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
public import FormalProof4FHE.HasteBoots.WhirHonestProducerCost
import all Init.Data.String.Defs

@[expose] public section
/-! Separation from nonce trials along all lookup and stage sampling paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceSampler
open WhirHonestNonceScope (Early Guarded seq blank earlyChild forget)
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

theorem earlyRetries (t : Table len) (attempts : ℕ) (pre : Input) :
    Early (retry pr fuel t attempts pre) := by
  induction attempts generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [retry]
    refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
    · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
      decide +kernel
    intro z
    split
    · exact blank _
    · exact ih _

theorem retries (t : Table len) (attempts : ℕ) (pre : Input) :
    Guarded (retry pr fuel t attempts pre) :=
  forget (earlyRetries pr fuel t attempts pre)

theorem earlyTables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Early (challenges pr fuel attempts n rs pre) := by
  induction n generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [challenges]
    refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
    · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
      decide +kernel
    intro y
    apply seq (earlyRetries _ _ _ _ _)
    intro z
    apply seq (ih _ _)
    exact fun _ => blank _

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Guarded (challenges pr fuel attempts n rs pre) :=
  forget (earlyTables pr fuel attempts n rs pre)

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

theorem earlySeries (tag : Input) (allowed : WhirHonestNonceScope.earlyLabel tag) (n : ℕ) (frames : Frames n) (pre : Input) :
    Early (draw pr fuel tag n frames pre) := by
  induction n generalizing pre with
  | zero => exact blank _
  | succ n ih =>
    rw [draw]
    apply seq (WhirHonestNonceScope.earlyDraw _ _ _ _ allowed)
    intro x
    apply seq (ih _ _)
    exact fun _ => blank _

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem earlyLayer (j : Index s) (pre : Input) :
    Early (WhirHonestGkrLayer.generate pr fuel c a x f j pre) := by
  unfold WhirHonestGkrLayer.generate
  refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro alpha
  refine seq (earlySeries _ _ _ ?_ _ _ _) ?_
  · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro t
  refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  exact fun _ => blank _

theorem layer (j : Index s) (pre : Input) :
    Guarded (WhirHonestGkrLayer.generate pr fuel c a x f j pre) :=
  forget (earlyLayer pr fuel c a x f j pre)

theorem earlyLayers (js : List (Index s)) (pre : Input) :
    Early (sweep pr fuel a x f js c pre) := by
  induction js generalizing c pre with
  | nil => exact blank _
  | cons j js ih =>
    rw [sweep]
    apply seq (earlyLayer _ _ _ _ _ _ _ _)
    exact fun _ => ih _ _

theorem layers (js : List (Index s)) (pre : Input) :
    Guarded (sweep pr fuel a x f js c pre) :=
  forget (earlyLayers pr fuel c a x f js pre)

theorem earlyGkr (pre : Input) :
    Early (WhirHonestGkrSampler.generate pr fuel c a x f pre) := by
  unfold WhirHonestGkrSampler.generate
  refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  intro first
  refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
  · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
    decide +kernel
  exact fun _ => earlyLayers _ _ _ _ _ _ _ _

theorem gkr (pre : Input) :
    Guarded (WhirHonestGkrSampler.generate pr fuel c a x f pre) :=
  forget (earlyGkr pr fuel c a x f pre)

end

section
variable {s t : Setup} {n m r : ℕ}

theorem earlyBranch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Early (produce pr fuel attempts p c a x f data msg) := by
  unfold produce
  apply seq
  · unfold WhirHonestDeltaSampler.generate
    apply seq
    · unfold WhirHonestLookupSampler.prepare
      apply seq (earlyChild _ _)
      intro u
      apply seq (earlyTables _ _ _ _ _ _)
      exact fun _ => earlyGkr _ _ _ _ _ _ _
    · intro mid
      refine seq (WhirHonestNonceScope.earlyDraw _ _ _ _ ?_) ?_
      · unfold WhirHonestNonceScope.earlyLabel WhirHonestNonceScope.stagePair WhirHonestScalarFrame.allowed WhirHonestScalarFrame.other
        decide +kernel
      exact fun _ => blank _
  · intro out
    apply seq (blank _)
    exact fun _ => blank _

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Guarded (produce pr fuel attempts p c a x f data msg) :=
  forget (earlyBranch pr fuel attempts p c a x f data msg)

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem earlyProducer :
    Early (generate pr fuel attempts a u h v b d) := by
  unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply seq (earlyBranch _ _ _ _ _ _ _ _ _ _)
  intro first
  apply seq (earlyBranch _ _ _ _ _ _ _ _ _ _)
  exact fun _ => blank _

theorem producer :
    Guarded (generate pr fuel attempts a u h v b d) :=
  forget (earlyProducer pr fuel attempts a u h v b d)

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
