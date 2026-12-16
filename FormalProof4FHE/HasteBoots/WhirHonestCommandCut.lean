module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun

@[expose] public section
/-! Stop before the first excess command and preserve the transcript up to that point. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCommandCut
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (cost value charge result)
open WhirSharedMachine (shared)
open WhirAcceptTransfer (event flagged)
open WhirHonestLogCount (count width)
noncomputable section

variable {A : Type} (p : Program (Option A)) (q : ℕ) (w : World)

def finish : Program (Option A) ⊕ Option A → Program (Option A)
  | .inl _ => .pure none
  | .inr o => .pure o

def stop := OracleProgram.bind (NativeProgramPrefix.take q p) finish

theorem log : (run (stop p q) (shared w)).run.2 = (run p (shared w)).run.2.take q := by
  rw [stop,OracleProgram.run_bind,ObservationReplay.run_bind,NativeProgramPrefix.take_run]
  have empty (x : Program (Option A) ⊕ Option A) : (run (finish x) (shared w)).run.2 = [] := by
    cases x <;> rfl
  dsimp only
  rw [empty,List.append_nil]
  exact (WhirPrefixCongruence.prefix_data p (shared w) q).1

theorem length : cost (stop p q) w = min q (cost p w) := by
  unfold cost
  rw [log,List.length_take]

theorem accept (a : A) :
    value (stop p q) w = some a ↔ cost p w ≤ q ∧ value p w = some a := by
  rw [stop,result]
  unfold value cost
  rw [NativeProgramPrefix.take_run,← (WhirPrefixCongruence.prefix_data p (shared w) q).2.2]
  cases (OracleProgram.runPrefix q p (shared w)).run.1 with
  | inl r => simp [finish,OracleProgram.run]
  | inr v =>
    rw [Sum.inr.injEq]
    rfl

theorem passes :
    value (stop p q) w ≠ none ↔ value p w ≠ none ∧ cost p w ≤ q := by
  simp only [Option.ne_none_iff_exists',accept]
  exact ⟨fun ⟨a,le,ok⟩ => ⟨⟨a,ok⟩,le⟩,fun ⟨⟨a,ok⟩,le⟩ => ⟨a,le,ok⟩⟩

theorem threshold (bad : A → Prop) (bits : ℕ) (bound : law (event p bad) ≤ 1 / 2^bits) :
    count (flagged p bad) * 2^bits ≤ 256 ^ width (flagged p bad) := by
  apply (WhirHonestLogCount.threshold _ bits).mp
  rw [WhirAcceptTransfer.mass] at bound
  exact le_trans (Finset.sum_le_sum (fun _ _ => (assignment_mass _ _).ge)) bound

end
end FormalProof4FHE.HasteBoots.WhirHonestCommandCut
