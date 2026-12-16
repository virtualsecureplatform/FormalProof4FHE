module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamScalar

@[expose] public section
/-! Bound distinct stream inputs throughout lookup production and stage sampling. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCollector
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open WhirHonestStreamScalar (Bound seqCost scalarCost pureCost)
open WhirHonestLookupCost (draws child)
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

def cap (attempts : ℕ) (s : Setup) :=
  7 + (WhirLookupLayout.count s.keys * (1+attempts) + 3 +
    draws (s := s) (List.finRange s.layers)) * 2

def budget (attempts : ℕ) (s t : Setup) := cap attempts s + cap attempts t

theorem retries (t : Table len) (attempts : ℕ) (pre : Input) :
    Bound w (retry pr fuel t attempts pre) (attempts*2) := by
  induction attempts generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [retry,Nat.succ_mul,Nat.add_comm (n*2)]
    apply seqCost w (scalarCost w pr _ _ _)
    intro z
    split
    · exact pureCost ..
    · exact ih _

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Bound w (challenges pr fuel attempts n rs pre) (n*(2+attempts*2)) := by
  induction n generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [challenges,Nat.succ_mul,Nat.add_comm (n*_),Nat.add_assoc]
    apply seqCost w (scalarCost w pr _ _ _)
    intro y
    apply seqCost w (retries pr fuel w _ _ _)
    intro z
    apply seqCost (v := 0) w (ih _ _)
    exact fun _ => pureCost ..

theorem series (tag : Input) (n : ℕ) (frames : Frames n) (pre : Input) :
    Bound w (draw pr fuel tag n frames pre) (n*2) := by
  induction n generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [draw,Nat.succ_mul,Nat.add_comm (n*2)]
    apply seqCost w (scalarCost w pr _ _ _)
    intro x
    apply seqCost (v := 0) w (ih _ _)
    exact fun _ => pureCost ..

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) :
    Bound w (WhirHonestGkrLayer.generate pr fuel c a x f j pre) ((j.val+3)*2) := by
  rw [show (j.val+3)*2 = 2+((j.val+1)*2+(2+0)) by ring]
  unfold WhirHonestGkrLayer.generate
  apply seqCost w (scalarCost w pr _ _ _)
  intro alpha
  apply seqCost w (series pr fuel w _ _ _ _)
  intro t
  apply seqCost w (scalarCost w pr _ _ _)
  exact fun _ => pureCost ..

theorem layers (js : List (Index s)) (pre : Input) :
    Bound w (sweep pr fuel a x f js c pre) (draws js * 2) := by
  induction js generalizing c pre with
  | nil => exact pureCost ..
  | cons j js ih =>
    rw [sweep,show draws (j::js) = j.val+3 + draws js by simp [draws],Nat.add_mul]
    apply seqCost w (layer pr fuel w _ _ _ _ _ _)
    exact fun _ => ih _ _

theorem gkr (pre : Input) :
    Bound w (WhirHonestGkrSampler.generate pr fuel c a x f pre)
      ((2 + draws (s := s) (List.finRange s.layers))*2) := by
  rw [Nat.add_mul, two_mul,Nat.add_assoc]
  unfold WhirHonestGkrSampler.generate
  apply seqCost w (scalarCost w pr _ _ _)
  intro first
  apply seqCost w (scalarCost w pr _ _ _)
  exact fun _ => layers pr fuel w _ _ _ _ _ _

variable {t : Setup} (attempts : ℕ)

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Bound w (produce pr fuel attempts p c a x f data msg) (cap attempts s) := by
  let groups := WhirLookupLayout.count s.keys
  let layers := draws (s := s) (List.finRange s.layers)
  let d := (2 : ℕ)
  rw [show cap attempts s =
      ((7+(groups*(d+attempts*d)+(2+layers)*d))+(d+0))+(0+0) by
        unfold cap groups layers d
        ring]
  unfold produce
  apply seqCost w
  · unfold WhirHonestDeltaSampler.generate
    apply seqCost w
    · unfold WhirHonestLookupSampler.prepare
      apply seqCost w (show Bound w (WhirDeltaExecution.beginChild pr p) 7 from WhirHonestStreamScalar.ofCost w (child _ _ _))
      intro u
      apply seqCost w (tables pr fuel w _ _ _ _)
      exact fun _ => gkr pr fuel w _ _ _ _ _
    · intro mid
      apply seqCost w (scalarCost w pr _ _ _)
      exact fun _ => pureCost ..
  · intro out
    apply seqCost w (pureCost ..)
    exact fun _ => pureCost ..

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)

theorem pair :
    Bound w (generate pr fuel attempts a u h v b d) (budget attempts s t) := by
  unfold budget generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply seqCost w (branch pr fuel w _ _ _ _ _ _ _ _)
  intro first
  apply seqCost (v := 0) w (branch pr fuel w _ _ _ _ _ _ _ _)
  exact fun _ => pureCost ..

private theorem coeffCost (r : ℕ) (pre : Input) :
    Bound w (coefficients pr fuel r pre) (r*2) := by
  induction r generalizing pre with
  | zero => exact pureCost ..
  | succ n ih =>
    rw [coefficients,Nat.succ_mul, Nat.add_comm (n*2)]
    apply seqCost w (scalarCost w pr _ _ _)
    intro x
    apply seqCost (v := 0) w (ih x.1)
    exact fun _ => pureCost ..

theorem stageCost {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : WhirHonestStageSampler.Plan cfg) :
    Bound w (WhirHonestStageSampler.generate cfg pr fuel a s) ((r+4)*2) := by
  let d := (2 : ℕ)
  rw [show (r+4)*2 = d+(d+(r*d+(d+(d+0)))) by unfold d; ring]
  unfold WhirHonestStageSampler.generate
  apply seqCost w (scalarCost w pr _ _ _)
  intro
  apply seqCost w (scalarCost w pr _ _ _)
  intro
  apply seqCost w (coeffCost pr fuel w _ _)
  intro
  apply seqCost w (scalarCost w pr _ _ _)
  intro
  apply seqCost w (scalarCost w pr _ _ _)
  exact fun _ => pureCost ..

variable
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

theorem packageCost :
    Bound w (WhirHonestPackageSampler.generate pr fuel a x) ((rl+rr+8)*2) := by
  rw [show (rl+rr+8)*2 = ((rl+4)*2+((rr+4)*2+0))+0 by ring]
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply seqCost w
  · apply seqCost w (stageCost pr fuel w _ _ _)
    intro
    apply seqCost w (stageCost pr fuel w _ _ _)
    exact fun _ => pureCost ..
  · exact fun _ => pureCost ..

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCollector
