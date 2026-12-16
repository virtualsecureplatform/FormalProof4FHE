module
public import FormalProof4FHE.HasteBoots.WhirHonestShortScalar

@[expose] public section
/-! Propagate a scalar overrun witness through both lookup branches and stage samplers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShortCollector
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open WhirHonestShortScalar (Bound seqCost scalarCost pureCost)
open WhirHonestLookupCost (draws child)
open WhirHonestProducerCost (cap budget)
open WhirHonestBranchProducer (produce)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirHonestProducerPair (generate)
open WhirStageReader (Spec)
open WhirStageExecution (coefficients)
open WhirLookupRetry (retry Rows challenges)
open WhirLookupWeights (Table)
open WhirHonestLoop (Frames draw)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestGkrSweep (sweep)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World) {len : ℕ}

variable {cut : ℕ} (pos : 0 < cut)
include pos

theorem retries (t : Table len) (attempts : ℕ) (pre : Input) :
    Bound pr cut w (retry pr fuel t attempts pre) (attempts*(cut+3)) := by
  induction attempts generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [retry,Nat.succ_mul,Nat.add_comm (n*(cut+3))]
    apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
    intro z
    split
    · exact pureCost ..
    · exact ih _

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Bound pr cut w (challenges pr fuel attempts n rs pre) (n*((cut+3)+attempts*(cut+3))) := by
  induction n generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [challenges,Nat.succ_mul,Nat.add_comm (n*_),Nat.add_assoc]
    apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
    intro y
    apply seqCost pr cut w (retries pr fuel w pos _ _ _)
    intro z
    apply seqCost (v := 0) pr cut w (ih _ _)
    exact fun _ => pureCost ..

theorem series (tag : Input) (n : ℕ) (frames : Frames n) (pre : Input) :
    Bound pr cut w (draw pr fuel tag n frames pre) (n*(cut+3)) := by
  induction n generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [draw,Nat.succ_mul,Nat.add_comm (n*(cut+3))]
    apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
    intro x
    apply seqCost (v := 0) pr cut w (ih _ _)
    exact fun _ => pureCost ..

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) :
    Bound pr cut w (WhirHonestGkrLayer.generate pr fuel c a x f j pre) ((j.val+3)*(cut+3)) := by
  rw [show (j.val+3)*(cut+3) = (cut+3)+((j.val+1)*(cut+3)+((cut+3)+0)) by ring]
  unfold WhirHonestGkrLayer.generate
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  intro alpha
  apply seqCost pr cut w (series pr fuel w pos _ _ _ _)
  intro t
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  exact fun _ => pureCost ..

theorem layers (js : List (Index s)) (pre : Input) :
    Bound pr cut w (sweep pr fuel a x f js c pre) (draws js * (cut+3)) := by
  induction js generalizing c pre with
  | nil => exact pureCost ..
  | cons j js ih =>
    rw [sweep,show draws (j::js) = j.val+3 + draws js by simp [draws],Nat.add_mul]
    apply seqCost pr cut w (layer pr fuel w pos _ _ _ _ _ _)
    exact fun _ => ih _ _

theorem gkr (pre : Input) :
    Bound pr cut w (WhirHonestGkrSampler.generate pr fuel c a x f pre)
      ((2 + draws (s := s) (List.finRange s.layers))*(cut+3)) := by
  rw [Nat.add_mul, two_mul,Nat.add_assoc]
  unfold WhirHonestGkrSampler.generate
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  intro first
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  exact fun _ => layers pr fuel w pos _ _ _ _ _ _

variable {t : Setup} (attempts : ℕ)

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Bound pr cut w (produce pr fuel attempts p c a x f data msg) (cap cut attempts s) := by
  let groups := WhirLookupLayout.count s.keys
  let layers := draws (s := s) (List.finRange s.layers)
  let d := cut+3
  rw [show cap cut attempts s =
      ((7+(groups*(d+attempts*d)+(2+layers)*d))+(d+0))+(0+0) by
        unfold WhirHonestProducerCost.cap groups layers d
        ring]
  unfold produce
  apply seqCost pr cut w
  · unfold WhirHonestDeltaSampler.generate
    apply seqCost pr cut w
    · unfold WhirHonestLookupSampler.prepare
      apply seqCost pr cut w (show Bound pr cut w (WhirDeltaExecution.beginChild pr p) 7 from .inl (child _ _ _))
      intro u
      apply seqCost pr cut w (tables pr fuel w pos _ _ _ _)
      exact fun _ => gkr pr fuel w pos _ _ _ _ _
    · intro mid
      apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
      exact fun _ => pureCost ..
  · intro out
    apply seqCost pr cut w (pureCost ..)
    exact fun _ => pureCost ..

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem pair :
    Bound pr cut w (generate pr fuel attempts a u h v b d) (budget cut attempts s t) := by
  unfold budget generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply seqCost pr cut w (branch pr fuel w pos _ _ _ _ _ _ _ _)
  intro first
  apply seqCost (v := 0) pr cut w (branch pr fuel w pos _ _ _ _ _ _ _ _)
  exact fun _ => pureCost ..

private theorem coeffCost (r : ℕ) (pre : Input) :
    Bound pr cut w (coefficients pr fuel r pre) (r*(cut+3)) := by
  induction r generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [coefficients,Nat.succ_mul, Nat.add_comm (n*(cut+3))]
    apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
    intro x
    apply seqCost (v := 0) pr cut w (ih x.1)
    exact fun _ => pureCost ..

theorem stageCost {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : WhirHonestStageSampler.Plan cfg) :
    Bound pr cut w (WhirHonestStageSampler.generate cfg pr fuel a s) ((r+4)*(cut+3)) := by
  let d := cut+3
  rw [show (r+4)*(cut+3) = d+(d+(r*d+(d+(d+0)))) by unfold d; ring]
  unfold WhirHonestStageSampler.generate
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  intro
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  intro
  apply seqCost pr cut w (coeffCost pr fuel w pos _ _)
  intro
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  intro
  apply seqCost pr cut w (scalarCost pr cut w pos _ _ _)
  exact fun _ => pureCost ..

variable
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

theorem packageCost :
    Bound pr cut w (WhirHonestPackageSampler.generate pr fuel a x) ((rl+rr+8)*(cut+3)) := by
  rw [show (rl+rr+8)*(cut+3) = ((rl+4)*(cut+3)+((rr+4)*(cut+3)+0))+0 by ring]
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply seqCost pr cut w
  · apply seqCost pr cut w (stageCost pr fuel w pos _ _ _)
    intro
    apply seqCost pr cut w (stageCost pr fuel w pos _ _ _)
    exact fun _ => pureCost ..
  · exact fun _ => pureCost ..

end
end FormalProof4FHE.HasteBoots.WhirHonestShortCollector
