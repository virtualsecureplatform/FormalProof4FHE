module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputOpening
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputExposure
@[expose] public section

/-! Deterministic split of `ConstructedGoldPbsRadixSplit.WrongInput` for an
accepted calibrated run observed in the log of an outer program.

The verifier's public known-input table is the negated mask half of the
claimed accumulator, twice (`public_entry`). If the candidate table of the
known-input source in the outer log has a row different from the negated
mask, then one of the following holds (`input_split`): the shared hash state
of the log fails; the known-input opening has an opening error on its log
view (`ConstructedGoldPbsInputOpening.Error`); the outer program has a
known-input compression hazard (`NativeGoldKeySwitchInputKernel.Hazard`) or a
receipt coverage or collision event.

Not claimed: any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputSplit
open ConstructedGoldPbsRadixSplit (WrongInput source entry rows_entry)
open ConstructedGoldPbsInputOpening (Known Error stage)
open ConstructedGoldPbsNttSplit (read)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldPbsExperiment (claimedAccumulator)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldKeySwitchMeaning (address)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Entry `half*1024+index` of the doubled negated first half of a list of
`2*1024` words is the negation of entry `index`. -/
theorem doubled_getD (words : List GoldWord) (size : words.length = 2*1024) (half : Bool) (index : ℕ) (inside : index < 1024) :
    ((words.take 1024).map NativeGoldArithmetic.neg ++ (words.take 1024).map NativeGoldArithmetic.neg).getD
        ((if half then 1 else 0)*2^10+index) 0 = NativeGoldArithmetic.neg (words.getD index 0) := by
  have length : ((words.take 1024).map NativeGoldArithmetic.neg).length = 1024 := by
    rw [List.length_map,List.length_take,size]
    decide
  have found : words[index]? = some (words.getD index 0) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    rfl
  have first : ((words.take 1024).map NativeGoldArithmetic.neg)[index]? = some (NativeGoldArithmetic.neg (words.getD index 0)) := by
    rw [List.getElem?_map,List.getElem?_take_of_lt inside,found]
    rfl
  rw [List.getD_eq_getElem?_getD]
  cases half
  · rw [show (if false = true then 1 else 0)*2^10+index = index by simp,
      List.getElem?_append_left (by rw [length]; exact inside),first]
    rfl
  · rw [show (if true = true then 1 else 0)*2^10+index = 1024+index by simp,
      List.getElem?_append_right (by rw [length]; omega),length,Nat.add_sub_cancel_left,first]
    rfl

variable {Memory : Type}

/-- The verifier's public known-input table reads, at position
`half*2^10+index`, as the negated mask of the claimed accumulator. -/
theorem public_entry (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (half : Bool) (index : Fin (2^10)) :
    goldValue (reached.product.front.table.values.getD ((if half then 1 else 0)*2^10+index.val) 0) =
      -claimedAccumulator ctx false index := by
  let single := (original ctx).monomial.accumulator.radix.ntt.single
  let batch := (original ctx).monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) single batch prior.progress.memory world
    reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext (original ctx) prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions (original ctx) memory world prior reached work progress
    computed
  have sources := ConstructedGoldClassicalKeySwitchEntry.initialized_sources (original ctx) memory world prior reached work progress computed
  have tableAt := (NativeGoldKeySwitchTables.input_spec (nativeContext (original ctx) prior).front.input reached.product.front.table
    front.table).2.1
  rw [dimensions.1] at tableAt
  rw [tableAt,doubled_getD _ dimensions.2.2.1 half index.val index.isLt,NativeGoldArithmetic.neg_value,sources.1]
  have position : address 1024 false index = index.val := by simp [address]
  change _ = -goldValue (ctx.proof.payload.sources.finalAccumulator.val.getD (address 1024 false index) 0)
  rw [position]
  rfl

/-- A wrong known-input candidate table of an accepted run in the log of
`outer` is a failure of the shared hash state of that log, an opening error of
the known-input opening, a known-input compression hazard of `outer`, or a
receipt event of `outer`. -/
theorem input_split {A : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (outer : OracleProgram.Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (wrong : WrongInput ctx.bundle dummy world (run outer world).run.2 (nativeContext (original ctx) prior).front.input.proof.input
      (claimedAccumulator ctx false)) :
    NativeRootFamilyLifetime.Bad dummy (run outer world).run.2 ∨
      (∃ known : Known dummy (original ctx) world prior reached (run outer world).run.2, Error known) ∨
      (∃ position, NativeGoldKeySwitchInputKernel.Hazard outer Memory (read ctx.bundle dummy) 9 position world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  classical
  let single := (original ctx).monomial.accumulator.radix.ntt.single
  let batch := (original ctx).monomial.accumulator.radix.ntt.batch
  rcases ConstructedGoldPbsInputOpening.known_or_bad dummy (original ctx) memory world prior reached work progress computed
      (run outer world).run.2 ((OracleProgram.run_replay outer).truthful world) observed with ⟨⟨known⟩⟩ | bad
  swap
  · exact Or.inl bad
  by_cases error : Error known
  · exact Or.inr (Or.inl ⟨known,error⟩)
  refine Or.inr (Or.inr ?_)
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full (original ctx) memory world prior reached _ computed
  have entered := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) single batch prior.progress.memory world
    reached _ entered.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions (original ctx) memory world prior reached work progress
    computed
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext (original ctx) prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBindingFrames.binding (nativeContext (original ctx) prior).front.parent
    (nativeContext (original ctx) prior).front.input world reached.product.front.bound front.bound dimensions.2.2.1.le dimensions.2.2.2.le
  have tableAt := NativeGoldKeySwitchTables.input_spec (nativeContext (original ctx) prior).front.input reached.product.front.table front.table
  have tableSize : reached.product.front.table.values.length ≤ 2048 := by
    rw [tableAt.2.1,List.length_append,List.length_map,List.length_take]
    have := dimensions.2.2.1
    omega
  have logged : (run (NativeGoldKeySwitchInput.program (stage (original ctx) prior reached) single prior.progress.memory) world).run.2.Sublist
      (run outer world).run.2 := by
    have payload : (run (NativeGoldKeySwitchInput.program (stage (original ctx) prior reached) single prior.progress.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchProgram.program (nativeContext (original ctx) prior) single batch prior.progress.memory) world).run.2 := by
      rw [NativeGoldKeySwitchProgram.program_observations (nativeContext (original ctx) prior) single batch prior.progress.memory world
          reached _ entered.2,
        NativeGoldKeySwitchNttHistory.observations _ single batch prior.progress.memory world reached.product.front reached.product.ntt
          reached.product.context _ native.front]
      exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
    exact payload.trans
      ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed (original ctx) memory world prior reached work progress computed).trans
        observed)
  have origin := NativeGoldKeySwitchInput.program_origin (stage (original ctx) prior reached) single prior.progress.memory world
    reached.product.front.work (.done reached.product.front.input) front.input
  have hashed := NativeGoldKeySwitchInputOpening.bound_context (stage (original ctx) prior reached) world reached.product.front.work origin.1
  rw [GoldContextCollision.context_run] at hashed
  have digest : reached.product.front.work.bound.context =
      InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx.bundle)) := (Option.some.inj hashed).symm
  have same : read ctx.bundle dummy false
        (reached.product.front.work.bound.context,(nativeContext (original ctx) prior).front.input.proof.input)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 reached.product.front.work.bound.context
          (nativeContext (original ctx) prior).front.input.proof.input) 4 =
      source ctx.bundle dummy world (run outer world).run.2 (nativeContext (original ctx) prior).front.input.proof.input := by
    rw [digest]
    rfl
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients
  have width : ((stage (original ctx) prior reached).input.parameters 3).width.val = 4 := geometry.2.1
  have rounds : ((stage (original ctx) prior reached).input.parameters 3).numVariables.val = 9 := geometry.1
  obtain ⟨half,different⟩ := wrong
  obtain ⟨index,differs⟩ := Function.ne_iff.mp different
  rw [rows_entry] at differs
  have inside : (if half then 1 else 0)*2^10+index.val < 2^9*4 := by
    have := index.isLt
    cases half <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact NativeGoldKeySwitchInputExposure.input_event dummy outer (stage (original ctx) prior reached) single prior.progress.memory world
    reached.product.front.work reached.product.front.input front.input logged
    (NativeTranscriptFraming.of_extension frames bound) tableSize width (read ctx.bundle dummy) 9 rounds
    ⟨_,inside,fun equal => differs (((congrArg (fun flat => entry flat _) same).symm.trans equal).trans
      (public_entry ctx memory world prior reached work progress computed half index))⟩
    ⟨known.receipt.call.value.val,known.evaluated,
      (ConstructedGoldPbsInputOpening.claim (ctx := original ctx) memory work progress computed known error).trans
        (congrArg (fun flat => List.ofFn (NativeGoldTailSource.fold 4 reached.product.front.work.sampled.pairs flat 0)) same.symm)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputSplit
