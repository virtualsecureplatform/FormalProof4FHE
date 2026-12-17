module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan

@[expose] public section
/-! Cover the mining log after an adaptive choice of packet on the same oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrefix
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared)
open WhirHonestAdaptivePlan (value cost charge)
open WhirHonestCompleteClear (Safe risk)
open WhirHonestMining (Good)
open OracleProgram (Program run)
noncomputable section

variable {X Y : Type} (pick : Program X) (next : X → Program Y)

def log (w : World) :=
  (history OracleProgramMachine.step (2^47) (OracleProgram.bind pick next) w).2

theorem covers (w : World) (hp : cost pick w ≤ 2^46)
    (hn : cost (next (value pick w)) w ≤ 2^29) :
    (run (next (value pick w)) (shared w)).run.2.Sublist (log pick next w) := by
  have size : cost (OracleProgram.bind pick next) w ≤ 2^47 := by
    rw [charge]
    omega
  unfold log history
  rw [OracleProgramMachine.take_run,
    (WhirPrefixCongruence.prefix_data (OracleProgram.bind pick next) (shared w) _).1,
    List.take_of_length_le size,OracleProgram.run_bind,ObservationReplay.run_bind]
  exact List.sublist_append_right _ _

theorem bound (pr : Digest) (fuel : ℕ) {g : ℕ} (grind : g = 17 ∨ g = 18) :
    law {w | ¬ (Safe pr fuel w (log pick next w) ∧ Good g 267 w)} ≤
      risk fuel (2^47) + 15 / 2^133 := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (WhirHonestCompleteClear.bound pr fuel OracleProgramMachine.step
      (OracleProgram.bind pick next) (2^47)) (WhirHonestPostRisk.nonce grind)))
  intro w bad
  by_cases h : Safe pr fuel w (log pick next w)
  · exact Or.inr (by by_contra no; exact bad ⟨h,no⟩)
  · exact Or.inl h
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrefix
