module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccounting
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldPbsExperiment (Reference claimedOutput)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

variable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)

abbrev history (e : Tape × World) (n : ℕ) :=
  (run (prefixProgram bundle setup a e.1 n) e.2).run.2

theorem setup_subset_history (e : Tape × World) (n : ℕ) :
    (run setup e.2).run.2 ⊆ history bundle setup a e n := by
  induction n with
  | zero => simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact fun _ h => h
  | succ n ih =>
    simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,WriterT.run_pure]
    exact List.Subset.trans ih (List.subset_append_left _ _)

theorem submitted_observed (e : Tape × World) (n : ℕ) (ctx : Context M) (mem : M)
    (sentNow : e ∈ sent bundle setup a n)
    (decoded : ((run setup e.2).run.1).decode ((state bundle (run setup e.2).run.1 a e n).machine.tapes 0) = some (ctx,mem)) :
    (run (program ctx mem) e.2).run.2.Sublist (history bundle setup a e (n+1)) := by
  have call : calls a (state bundle (run setup e.2).run.1 a e n) = true := sentNow
  simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value,advanceProgram,call,
    ↓reduceIte,verifyProgram,decoded,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

/-- These alternatives refer to the true external history, including honest
setup and verifier reads, regardless of which requests a comparison machine issued. -/
theorem bad_history_cases (dummy : Digest) (e : Tape × World) (n : ℕ)
    (auth : Authenticated setup) (bad : badAt bundle setup a e n) :
    let log := history bundle setup a e (n+1)
    let d := (run setup e.2).run.1
    NativeRootFamilyLifetime.Bad dummy log ∨
    ∃ (ctx : Context M) (mem : M),
      d.decode ((state bundle d a e n).machine.tapes 0) = some (ctx,mem) ∧
      ∃ prior reached work progress, ∃
        (verified : (run (program ctx mem) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress)))),
        ConstructedGoldPbsBlindKeyWork.Open (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables)
          (ConstructedGoldPbsBlindSplit.tables dummy e.2 log ctx) ctx ∨
        ConstructedGoldPbsAmbientSplit.ViewResidual dummy ctx mem e.2 log prior reached work progress verified (reference d ctx) := by
  intro log d
  obtain ⟨called,ctx,mem,decoded,⟨_,_,_,prior,reached,work,progress,verified⟩,wrong⟩ := bad
  have truthful := (OracleProgram.run_replay (prefixProgram bundle setup a e.1 (n+1))).truthful e.2
  have observed := submitted_observed bundle setup a e n ctx mem called decoded
  rcases ConstructedGoldPbsAmbientSplit.split dummy ctx mem e.2 log truthful observed prior reached work progress
      verified (reference d ctx) wrong with root | blind | framing | view
  · exact Or.inl root
  · obtain ⟨primitive,setupDecoded,committed⟩ := auth e.2 _ ctx mem decoded
    have chain := ConstructedGoldPbsBlindFrontend.chain dummy log ctx mem e.2 prior _ verified (reference d ctx)
      setupDecoded.1 setupDecoded.2.1 primitive blind
    rcases ConstructedGoldPbsBlindKeyWork.chain_cases _ _ _ _ chain with keys | rest
    · have included := setup_subset_history bundle setup a e (n+1)
      have honest := ConstructedGoldPbsForged.blindCommitted_mono _ _ _ _ _ included _ _ committed
      exact Or.inl (ConstructedGoldPbsBlindKeyBinding.wrongKeyRows_bad dummy ctx mem e.2 prior reached work progress verified
        log truthful observed _ (reference d ctx) honest keys)
    · exact Or.inr ⟨ctx,mem,decoded,prior,reached,work,progress,verified,Or.inl rest⟩
  · exact (framing (ConstructedGoldClassicalExtractionZeroFrames.standard_single ctx mem e.2 prior reached work progress verified)).elim
  · exact Or.inr ⟨ctx,mem,decoded,prior,reached,work,progress,verified,Or.inr view⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
