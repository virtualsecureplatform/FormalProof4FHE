module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawProgram

@[expose] public section
/-! Observation budget for the scalar program through eta, including
the two k-round series and all failure paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirHonestLoop (Frames draw)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirHonestDrawProgram (Job program)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World)

theorem series (tag : Input) (n : ℕ) (f : Frames n) (pre : Input) :
    Entries (draw pr fuel tag n f pre) w (n*(fuel+3)) := by
  induction n generalizing pre with
  | zero => exact Entries.pure _ _ _
  | succ n ih =>
    rw [draw,Nat.succ_mul,Nat.add_comm (n*(fuel+3))]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro x
    apply seqCost (v := 0) w (ih _ x.1)
    exact fun _ => Entries.pure _ _ _

variable {n m k : ℕ}

theorem gate (c : Circuit n m k) (a : Memory) (lin : K) (pre : Input) :
    Entries (WhirHonestGate.generate pr fuel c a lin pre) w ((2*k+1)*(fuel+3)) := by
  let d := fuel+3
  rw [show (2*k+1)*(fuel+3) = k*d + (d + (k*d + 0)) by unfold d; ring]
  unfold WhirHonestGate.generate
  apply seqCost w (series _ _ _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  unfold WhirForkExecution.guard
  split
  · exact seqCost w (series _ _ _ _ _ _ _) fun _ => Entries.pure _ _ _
  · exact Entries.pure _ _ _

def budget (fuel k : ℕ) := (2*k+5)*(fuel+3)

theorem total [NeZero k] (j : Job n m k) : Entries (program pr fuel j) w (budget fuel k) := by
  let d := fuel+3
  rw [show budget fuel k = d + ((2*k+1)*d + (d + (d + d))) by unfold d budget; ring]
  unfold program
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (gate _ _ _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  exact seqCost w (scalarCost _ _ _ _ _) fun _ => scalarCost _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawCost
