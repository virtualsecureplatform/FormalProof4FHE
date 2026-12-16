module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowExposure

@[expose] public section
/-! Count trials after preparation using the verifier's own command budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowTrials
open WhirRowSearch WhirSharedMachine WhirParameters
open WhirHonestWindowExposure (failure adaptive prefixLog log_eq)
open WhirGoldFour (K)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys mem_keys)
open WhirGamma (observed)
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {X S R V : Type} (prep : OracleProgram.Program X) (q b : ℕ)
    (step : S → OracleMachine.Command S R) (start : S) (profile : Digest)

def Window (u : World) :=
  ∀ x, x ∉ keys (path prep u) → seen step x q start u = true →
    ∃ j : Fin b, first step (history step ((path prep u).length + j.val) start u) = some x

theorem suffix {Y : Type} (f : X → OracleProgram.Program Y) (u : World)
    (le : (path (f (WhirGroundQueries.answer prep u)) u).length ≤ b) :
    Window prep q b OracleProgramMachine.step (OracleProgram.bind prep f) u := by
  let prog := OracleProgram.bind prep f
  let n := (path prep u).length
  have log (m : ℕ) : (history OracleProgramMachine.step m prog u).2 =
      (path prep u ++ path (f (WhirGroundQueries.answer prep u)) u).take m := by
    rw [history,OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
    unfold prog
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    rfl
  intro x free seenQ
  have seenB : seen OracleProgramMachine.step x (n+b) prog u = true := by
    change seen OracleProgramMachine.step x q prog u = true at seenQ
    unfold seen at seenQ ⊢
    rw [log] at seenQ
    rw [log,List.take_of_length_le (by rw [List.length_append]; exact Nat.add_le_add_left le _)]
    obtain ⟨o,mem,hit⟩ := List.any_eq_true.mp seenQ
    exact List.any_eq_true.mpr ⟨o,List.mem_of_mem_take mem,hit⟩
  obtain ⟨i,hi⟩ := first_observation OracleProgramMachine.step _ _ _ _ seenB
  have lower : n ≤ i.val := by
    by_contra! lt
    have before := WhirLiftFreeze.observed OracleProgramMachine.step prog n u ⟨i.val,lt⟩ x hi
    unfold seen at before
    rw [log, List.take_left] at before
    exact free ((mem_keys _ _).mpr before)
  refine ⟨⟨i.val-n,by omega⟩,?_⟩
  change first OracleProgramMachine.step (history OracleProgramMachine.step (n+(i.val-n)) prog u) = _
  rw [Nat.add_sub_of_le lower]
  exact hi

theorem trials (tag : Input) (inspect : ℕ → Input → World → Execution V)
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ (b : ENNReal) * ((E : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, (path prep u).length ≤ q → Window prep q b step start u →
        ∀ pre z, streamKey profile tag pre ∉ keys (path prep u) →
        observed step start profile q tag pre u z →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = v) → ¬ test pre v z := by
  let hit := fun f (i : Fin b) => failure profile tag prep q step start (inspect f) test i
  let all := fun n : ℕ => {u | ∀ f ≥ n, u ∈ ⋃ i, hit f i}
  have mono : Monotone all := fun _ _ h _ hu f hf => hu f (h.trans hf)
  refine ⟨⋃ n, all n,?_,?_⟩
  · rw [mono.measure_iUnion]
    apply iSup_le
    intro n
    refine (measure_mono (show all n ⊆ ⋃ i, hit n i from fun _ h => h n le_rfl)).trans
      ((measure_iUnion_fintype_le law (hit n)).trans ?_)
    simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin b => fun _ => adaptive profile tag prep q step start (inspect n)
        (certified n) (safe n) test E small i)
  · rintro u outside le win pre z free ⟨key,sample⟩ v ⟨n,stable⟩ bad
    obtain ⟨i,hi⟩ := win _ free key
    rw [← log_eq prep q u le] at hi free
    apply outside
    exact Set.mem_iUnion.mpr ⟨n,fun f hf => Set.mem_iUnion.mpr
      ⟨i,pre,z,hi,free,sample,by rw [stable f hf]; exact bad⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowTrials
