module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRisk

@[expose] public section
/-! Deterministic observation caps for the two sampling loops in a
lookup branch. These count starts and receipts on the actual log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLookupCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeBabyBearLookupLogBudget (Entries)
open WhirHonestStageRisk (seqCost scalarCost)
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

theorem child (p : WhirDeltaParent.Parent) :
    Entries (WhirDeltaExecution.beginChild pr p) w 7 := by
  unfold Entries WhirDeltaExecution.beginChild WhirDeltaParent.fork
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,TypedTranscriptChild.run_forkCore]
  exact Nat.le_refl 7

theorem retries (t : Table len) (attempts : ℕ) (pre : Input) :
    Entries (retry pr fuel t attempts pre) w (attempts*(fuel+3)) := by
  induction attempts generalizing pre with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [retry,Nat.succ_mul,Nat.add_comm (n*(fuel+3))]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro z
    split
    · exact Entries.pure _ _ _
    · exact ih _

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) :
    Entries (challenges pr fuel attempts n rs pre) w (n*((fuel+3)+attempts*(fuel+3))) := by
  induction n generalizing pre with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [challenges,Nat.succ_mul,Nat.add_comm (n*_),Nat.add_assoc]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro y
    apply seqCost w (retries _ _ _ _ _ _)
    intro z
    apply seqCost (v := 0) w (ih _ _)
    exact fun _ => Entries.pure _ _ _

theorem series (tag : Input) (n : ℕ) (frames : Frames n) (pre : Input) :
    Entries (draw pr fuel tag n frames pre) w (n*(fuel+3)) := by
  induction n generalizing pre with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [draw,Nat.succ_mul,Nat.add_comm (n*(fuel+3))]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro x
    apply seqCost (v := 0) w (ih _ _)
    exact fun _ => Entries.pure _ _ _

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) :
    Entries (WhirHonestGkrLayer.generate pr fuel c a x f j pre) w ((j.val+3)*(fuel+3)) := by
  rw [show (j.val+3)*(fuel+3) = (fuel+3)+((j.val+1)*(fuel+3)+((fuel+3)+0)) by ring]
  unfold WhirHonestGkrLayer.generate
  apply seqCost w (scalarCost _ _ _ _ _)
  intro alpha
  apply seqCost w (series _ _ _ _ _ _ _)
  intro t
  apply seqCost w (scalarCost _ _ _ _ _)
  exact fun _ => Entries.pure _ _ _

def draws (js : List (Index s)) := (js.map fun j => j.val+3).sum

theorem layers (js : List (Index s)) (pre : Input) :
    Entries (sweep pr fuel a x f js c pre) w (draws js * (fuel+3)) := by
  induction js generalizing c pre with
  | nil => exact Entries.pure _ _ _
  | cons j js ih =>
    rw [sweep,show draws (j::js) = j.val+3 + draws js by simp [draws],Nat.add_mul]
    apply seqCost w (layer _ _ _ _ _ _ _ _ _)
    exact fun _ => ih _ _

theorem gkr (pre : Input) :
    Entries (WhirHonestGkrSampler.generate pr fuel c a x f pre) w
      ((2 + draws (s := s) (List.finRange s.layers))*(fuel+3)) := by
  rw [Nat.add_mul, two_mul,Nat.add_assoc]
  unfold WhirHonestGkrSampler.generate
  apply seqCost w (scalarCost _ _ _ _ _)
  intro first
  apply seqCost w (scalarCost _ _ _ _ _)
  exact fun _ => layers _ _ _ _ _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestLookupCost
