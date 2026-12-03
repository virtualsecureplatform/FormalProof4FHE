module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSetup
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyView
@[expose] public section

/-! Binding of the bootstrapping-key sources of the calibrated native
Goldilocks PBS verifier to an honestly committed reference key.

Claimed: under `ConstructedGoldPbsBlindSetup.blindCommitted`, in a truthful
history containing the observations of an accepted standard-entry run, the
candidate tables of all sixteen bootstrapping-key roots read, on the 728
active rounds, as the transforms of the reference key rows, or the history
is root-family `Bad` (`keyRows_committed`); i.e.
`ConstructedGoldPbsBlindSplit.WrongKeyRows` implies `Bad` (`wrongKeyRows_bad`).
The source view used is that of the key factor opening of the first product
relation (`ConstructedGoldPbsBlindKeyView.key_view`).

Not claimed: any statement about padding rounds; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyBinding
open ConstructedGoldPbsBlindSetup (blindCommitted candidate_committed radius_margin)
open ConstructedGoldPbsBlindSplit (WrongKeyRows tables rootTable contextDigest poly slot)
open ConstructedGoldPbsExperiment (Reference)
open ConstructedGoldClassicalStandardEntry (program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open ClassicalGoldRoleBundle (parameters)
open NativeFields (Goldilocks)
open BlindRotationNTT (transform)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Under the honest bootstrapping-key commitment, every key candidate table
of an accepted run reads as the transform of the reference key row on the
active rounds, or the history is root-family `Bad`. -/
theorem keyRows_committed {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history) (psi : Goldilocks)
    (key : NativePBS.PublicKey NativeFields.goldilocksModulus 1024 728 8 13)
    (committed : blindCommitted (parameters ctx.bundle .coefficients) psi world history ctx.binary.roots.val key) :
    (∀ (round : Fin 728) (half : Bool) (level : Fin 8) (target : Bool),
      poly ((tables dummy world history ctx).key half level) round.val target = transform 10 psi (key.blind round half level target)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inr bad
  left
  intro round half level target
  have bound : slot half level < 16 := by
    have := level.isLt
    unfold slot
    cases half <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega
  obtain ⟨single,prepared,origin,same,listed,⟨view⟩⟩ :=
    (ConstructedGoldPbsBlindKeyView.key_view dummy ctx memory world prior reached work progress computed history truthful observed
      ⟨slot half level,bound⟩).resolve_right bad
  obtain ⟨root,found,table,payload,reads,encoded,rootAt,hashed⟩ := committed half level
  have equal : single.root = root := Option.some.inj (listed.symm.trans found)
  have candidate := (candidate_committed ctx.bundle dummy single world prepared history origin view truthful same
    (radius_margin ctx.bundle) table payload encoded (equal.trans rootAt) hashed 4).resolve_right bad
  have hashedAt := view.hashed
  rw [same] at hashedAt
  have context : view.context = contextDigest ctx.bundle world :=
    Option.some.inj (hashedAt.symm.trans
      (congrArg Prod.fst (NativeGoldPbsParameters.context_exact (parameters ctx.bundle .coefficients) world)))
  have selected : ctx.binary.roots.val.getD (slot half level) dummy = single.root := by
    rw [List.getD_eq_getElem?_getD,listed]
    rfl
  have keyTable : (tables dummy world history ctx).key half level =
      NativeGoldRelationCandidates.reading (parameters ctx.bundle .coefficients) table 4 := by
    change rootTable ctx.bundle dummy world history ctx.binary.roots.val (slot half level) = _
    unfold rootTable
    rw [selected,← context]
    exact candidate
  rw [keyTable]
  exact reads round target

/-- `WrongKeyRows` against an honestly committed bootstrapping key is the hash event of the history. -/
theorem wrongKeyRows_bad {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history) (psi : Goldilocks) (reference : Reference)
    (committed : blindCommitted (parameters ctx.bundle .coefficients) psi world history ctx.binary.roots.val reference.key)
    (wrong : WrongKeyRows psi (tables dummy world history ctx) reference) : NativeRootFamilyLifetime.Bad dummy history := by
  rcases keyRows_committed dummy ctx memory world prior reached work progress computed history truthful observed psi reference.key
    committed with rows | bad
  · obtain ⟨round,half,level,target,different⟩ := wrong
    exact (different (rows round half level target)).elim
  · exact bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyBinding
