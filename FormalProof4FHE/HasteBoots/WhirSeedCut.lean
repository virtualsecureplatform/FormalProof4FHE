module
public import FormalProof4FHE.HasteBoots.WhirAttemptReceipt

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSeedCut
open InputIndexedOracle NativeTranscript
open ObservationReplay (footprint)
open WhirJointQueries (Seed Nonce powInput seedPhase)
open WhirFoldTransfer (Attempt fresh)
open WhirSharedMachine (history shared)
open WhirAttemptReceipt (Current Available Known)
open WhirFirstTouch (Seen)
open WhirAttemptKey (Valid)
open WhirForkExecution (Passed)
open WhirProofRounds (draw Queries)
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    {q t b g : ℕ} {s : Seed} {n : Nonce} {u : World} {pre log : List Observation}

def Clean (t : ℕ) (s : Seed) (n : Nonce) (pre : List Observation) :=
  fresh t (⟨s,n,0,0,0⟩ : Attempt 0 0) pre

theorem shrink (h : Clean t s n pre) (sub : log <+: pre) : Clean t s n log := by
  intro i hi
  obtain ⟨o,mem,hit⟩ := Finset.mem_biUnion.mp hi
  exact h i (Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
    ((sub.map WhirSharedMachine.view).subset (List.mem_toFinset.mp mem)),hit⟩)

/-- Freshness through the seed response pins the first exposure to the
very next hash, even if the seed bytes occurred elsewhere in the log. -/
theorem locate (valid : Valid s) (clean : Clean t s n pre)
    {d : Fin 64 → Byte}
    (sub : pre ++ [.hash (powInput s n) (List.ofFn d)] <+: (history step q start u).2)
    {i : Fin (q+1)} (cur : Current step start q t s n u i) :
    (history step i start u).2 = pre := by
  have bound := sub.length_le.trans (OracleMachineExposure.log_length_le step q start (shared u))
  simp only [List.length_append,List.length_singleton] at bound
  have cut : (history step pre.length start u).2 = pre := by
    rw [show (history step pre.length start u).2 = (history step q start u).2.take pre.length
      from OracleMachineExposure.log_take step _ _ (by omega) start (shared u)]
    exact (List.prefix_iff_eq_take.mp ((List.prefix_append _ _).trans sub)).symm
  have lo : pre.length ≤ i.val := by
    by_contra! lt
    have h : (history step (i.val+1) start u).2 <+: (history step pre.length start u).2 :=
      OracleMachine.log_prefix step _ _ lt start (shared u)
    rw [cut] at h
    exact cur.2 (shrink clean h)
  have hi : i.val ≤ pre.length := by
    by_contra! lt
    have sub' : pre ++ [.hash (powInput s n) (List.ofFn d)] <+: (history step i start u).2 := by
      rw [show (history step i start u).2 = (history step q start u).2.take i.val
        from OracleMachineExposure.log_take step _ _ (by omega) start (shared u)]
      rw [List.prefix_iff_eq_take,List.take_take,min_eq_left (by simpa using lt)]
      exact List.prefix_iff_eq_take.mp sub
    have seen : Seen (history step i start u).2 s n :=
      ⟨d,sub'.subset (by simp)⟩
    exact WhirFirstTouch.spent step start (a := (⟨s,n,0,0,0⟩ : Attempt 0 0)) valid seen t cur.1
  rw [le_antisymm hi lo,cut]

theorem drawPrefix (tr : Transcript) (u : World) (n : Nonce) (g b t : ℕ) :
    let s := (seedPhase tr u).run.1
    (seedPhase tr u).run.2 ++ [.hash (powInput s n) (List.ofFn (block u (powInput s n) 0 64))]
      <+: (OracleProgram.run (draw tr n g b t) (shared u)).run.2 := by
  intro s
  rw [List.prefix_iff_eq_take]
  rfl

/-- A successful draw after an untouched prefix needs no uniqueness
condition on any earlier seed output. -/
theorem ordered {tr : Transcript} {a : Queries}
    (ok : Passed u log (draw tr n g b t) a)
    (sub : pre ++ (OracleProgram.run (draw tr n g b t) (shared u)).run.2 <+:
      (history step q start u).2)
    (clean : Clean t a.seed n (pre ++ (seedPhase tr u).run.2)) :
    Available step start q t a.seed n u ∧
    ∀ i, Current step start q t a.seed n u i → pre <+: (history step i start u).2 := by
  have eq := (WhirProofRounds.drawn ok).1
  rw [eq] at clean ⊢
  obtain ⟨rest,eq'⟩ := drawPrefix tr u n g b t
  rw [← eq',← List.append_assoc,← List.append_assoc] at sub
  have cut := (List.prefix_append _ _).trans sub
  have hit := fun i (cur : Current step start q t (seedPhase tr u).run.1 n u i) =>
    locate step start (WhirAttemptKey.valid tr u) clean cut cur
  constructor
  · intro i cur _ _
    change Known (WhirCompletion.extra t u (history step i start u).2 ++ (history step i start u).2) _
    rw [hit i cur]
    apply WhirAttemptReceipt.adjacent
    rw [WhirJointQueries.seedPhase,challenge_observations,List.getLast?_append_of_ne_nil _ (by simp)]
    simp
    rfl
  · intro i cur
    rw [hit i cur]
    exact List.prefix_append _ _

end
end FormalProof4FHE.HasteBoots.WhirSeedCut
