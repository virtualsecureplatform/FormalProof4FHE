module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearKernel
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearClaims
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixLookup
public import FormalProof4FHE.HasteBoots.GlobalReferenceBad
@[expose] public section

/-! Deterministic split of `ConstructedGoldPbsRadixSplit.WrongReconstruction`
for an accepted calibrated run observed in the log of an outer program.

Claimed: an interpreted native query folds a cube of lane width 4 to the
native packed fold of its natural reading (`fold_candidate`); the natural
reading of a linear candidate table of the final radix stage is the flat
candidate table of its registry root, and so is every entry (`natural_tables`,
`tables_entry`); if the linear relations fail at some position of the
candidate tables in the outer log, then one of the following holds
(`linear_split`): the shared hash state of the log fails; one of the 28 linear
openings has an opening error on its log view
(`ConstructedGoldPbsLinearOpening.Error`); the outer program has a
common-query hazard (`ConstructedGoldPbsLinearKernel.Hazard`); or one of the four events of
`GlobalReferenceBad.OtherBad` holds for the outer program.

Not claimed: any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearSplit
open ConstructedGoldPbsRadixSplit (WrongReconstruction Reconstructed source sources entry)
open ConstructedGoldPbsLinearOpening (Opened Error)
open ConstructedGoldPbsLinearKernel (Hazard stage)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldRadixLayout (Spec linearSource)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldCoefficientsQuery (Pair)
open NativeTranscriptFraming (Framed)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
open MatrixFold (Cube)
noncomputable section

/-- An interpreted native query folds a cube of lane width 4 to the native
packed fold of the natural reading of the cube. -/
theorem fold_candidate {w n : ℕ} (four : w = 4) (pairs : List Pair) (query : ExtensionQuery.Broadcast Goldilocks w n)
    (read : NativeGoldCoefficientsQuery.interpret w n ⟨pairs,none⟩ = some query) (cube : Cube n → Fin w → Goldilocks)
    (lane : Fin w) :
    query.query.fold cube lane = NativeGoldTailSource.fold 4 pairs (natural cube 4) 0 (Fin.cast four lane) := by
  subst four
  have length : pairs.length = n := by
    have lists := congrArg List.length (QueryRectangularNativeMeaning.interpreted_list _ _ _ _ read)
    rw [PackedSumcheckSubclaim.Query.length_toList,List.length_map] at lists
    exact lists.symm
  exact congrFun (List.ofFn_injective (ConstructedGoldPbsNttOpenings.query_fold pairs length query read cube)) lane

private def reference (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) (dummy : Digest) : NativeGoldBatchPcsProgram.Context :=
  ⟨ctx.runtime.tables,parameters bundle .finalCoefficients,ctx.parent,dummy,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,
    ⟨⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩⟩,0⟩

/-- The natural reading of a linear candidate table of the final radix stage
is the flat candidate table of its registry root. -/
theorem natural_tables {Memory : Type} (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (layout : Spec ctx reached) (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+2)) :
    natural (OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy history factor) 4 =
      source bundle dummy world history (linearSource layout factor).root :=
  (congrArg (fun cube => natural cube 4) (ConstructedGoldNativeSource.publicCube_eq_logical bundle .finalCoefficients
    (reference bundle ctx dummy) dummy _ (linearSource layout factor).root history)).symm.trans
    (ConstructedGoldPbsNttOpenings.natural_public bundle (reference bundle ctx dummy) dummy _ _ history 4)

/-- A linear candidate table of the final radix stage reads the flat candidate
table of its registry root at `lane+4*cell`. -/
theorem tables_entry {Memory : Type} (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (layout : Spec ctx reached) (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+2))
    (cell : Cube (parameters bundle stage).numVariables.val) (lane : Fin (parameters bundle stage).width.val) :
    entry (source bundle dummy world history (linearSource layout factor).root)
        (lane.val+4*(FlatMatrixFold.index _ cell).val) =
      OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy history factor cell lane := by
  have width : (parameters bundle stage).width.val = 4 := (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.1
  have small : lane.val < 4 := Nat.lt_of_lt_of_eq lane.isLt width
  have quotient : (lane.val+4*(FlatMatrixFold.index _ cell).val)/4 = (FlatMatrixFold.index _ cell).val := by omega
  have remainder : (lane.val+4*(FlatMatrixFold.index _ cell).val)%4 = lane.val := by omega
  rw [← natural_tables bundle ctx world reached layout dummy history factor]
  unfold entry natural
  rw [dite_eq_left ⟨by rw [quotient]; exact (FlatMatrixFold.index _ cell).isLt,by
    change _%4 < (parameters bundle stage).width.val; rw [remainder]; exact lane.isLt⟩]
  congr 1
  · apply (FlatMatrixFold.index _).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact quotient
  · exact Fin.ext remainder

/-- A failed linear relation on the candidate tables of an accepted run in the
log of `outer` is a failure of the shared hash state of that log, an opening
error of one of the linear openings, a common-query hazard of `outer`, or one
of the parent-seed, context target and receipt events of `outer`. -/
theorem linear_split {A Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (outer : OracleProgram.Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (wrong : WrongReconstruction ctx.bundle dummy world (run outer world).run.2 (nativeContext (original ctx) prior).front.input.proof.input
      (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) :
    NativeRootFamilyLifetime.Bad dummy (run outer world).run.2 ∨
      (∃ slot, ∃ opened : Opened dummy (original ctx) world prior reached (run outer world).run.2 slot, Error opened) ∨
      (∃ position, Hazard outer ctx.bundle Memory dummy position world) ∨
      GlobalReferenceBad.OtherBad outer world := by
  classical
  let single := (original ctx).monomial.accumulator.radix.ntt.single
  let batch := (original ctx).monomial.accumulator.radix.ntt.batch
  have counted := ConstructedGoldPbsLinearOpening.count (original ctx) memory world prior reached work progress computed
  have digits := ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (run outer world).run.2
  · exact Or.inl bad
  have each : ∀ slot : Fin 28, Nonempty (Opened dummy (original ctx) world prior reached (run outer world).run.2 slot.val) :=
    fun slot => (ConstructedGoldPbsLinearOpening.opened_or_bad dummy (original ctx) memory world prior reached work progress computed
      (run outer world).run.2 ((OracleProgram.run_replay outer).truthful world) observed slot.val (by
        rw [counted.2.2,digits]
        exact slot.isLt)).resolve_right bad
  have opened := fun slot => Classical.choice (each slot)
  by_cases error : ∃ slot, Error (opened slot)
  · obtain ⟨slot,failed⟩ := error
    exact Or.inr (Or.inl ⟨slot.val,opened slot,failed⟩)
  have right : ∀ slot, ¬Error (opened slot) := fun slot failed => error ⟨slot,failed⟩
  by_cases other : GlobalReferenceBad.OtherBad outer world
  · exact Or.inr (Or.inr (Or.inr other))
  refine Or.inr (Or.inr (Or.inl ?_))
  have entered := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) single batch prior.progress.memory world
    reached _ entered.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context
    native.context
  have parent : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product (original ctx) memory world prior reached work progress computed
  have logged : (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.2.Sublist
      (run outer world).run.2 := by
    have inSwitch : (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchProgram.program (nativeContext (original ctx) prior) single batch prior.progress.memory) world).run.2 := by
      rw [NativeGoldKeySwitchProgram.program_observations (nativeContext (original ctx) prior) single batch prior.progress.memory world
        reached _ entered.2]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact inSwitch.trans
      ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed (original ctx) memory world prior reached work progress computed).trans
        observed)
  have roles := (ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed).2
  have layout := (NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).2.1
  have bits := (ConstructedGoldClassicalLinearStoppingBound.canonical ctx memory world prior reached work progress computed).2
  have geometry := ConstructedGoldPbsRadixLookup.digits ctx memory world prior reached work progress computed
  have opening := ConstructedGoldPbsLinearOpening.roots (dummy := dummy) (history := (run outer world).run.2) (ctx := original ctx)
    memory work progress computed digits
  have width : (parameters ctx.bundle stage).width.val = 4 := (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients).2.1
  have arity : (parameters ctx.bundle stage).numVariables.val = 9 := (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients).1
  have radixValue : ((NativeGoldPbsDigits.radix reached.context.input.config.bits : ℕ) : Goldilocks) = 32 := by
    rw [bits,show NativeGoldPbsDigits.radix 5 = 32 from rfl,Nat.cast_ofNat]
  have rootAt (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) (slot : Fin 28) (same : factor.val = slot.val) :
      (linearSource layout factor).root = (opened slot).receipt.call.source.root := by
    have found : reached.radix.assembly.linear.val[factor.val]? = some (linearSource layout factor) := by
      unfold NativeGoldRadixLayout.linearSource
      rw [List.get_eq_getElem]
      exact List.getElem?_eq_getElem _
    rw [same] at found
    rw [Option.some.inj (found.symm.trans (opened slot).source)]
  have inputRoot : (linearSource layout DecompositionLinear.input).root = (nativeContext (original ctx) prior).front.input.proof.input :=
    (rootAt DecompositionLinear.input ⟨0,by decide⟩ rfl).trans (opening.1 _)
  have digitRoot (i : Fin reached.radix.bound.geometry.digits.val) : (linearSource layout (DecompositionLinear.digit i)).root =
      (nativeContext (original ctx) prior).front.input.proof.coefficients.val.getD i.val dummy :=
    (rootAt (DecompositionLinear.digit i) ⟨1+i.val,by have := i.isLt; omega⟩
      (by change i.val+1 = 1+i.val; omega)).trans (opening.2.1 i.val (by have := i.isLt; omega) _)
  have borrowRoot (j : Fin (reached.radix.bound.geometry.digits.val+1)) : (linearSource layout (DecompositionLinear.borrow j)).root =
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val.getD j.val dummy :=
    (rootAt (DecompositionLinear.borrow j) ⟨14+j.val,by have := j.isLt; omega⟩
      (by change reached.radix.bound.geometry.digits.val+1+j.val = 14+j.val; omega)).trans
      (opening.2.2 j.val (by have := j.isLt; omega) _)
  have false : ¬DecompositionLinear.Relation ((NativeGoldPbsDigits.radix reached.context.input.config.bits : ℕ) : Goldilocks)
      (OriginalGoldLinearCompression.tables ctx.bundle stage reached.context world reached.radix layout dummy (run outer world).run.2) := by
    intro valid
    obtain ⟨position,inside,failed⟩ := wrong
    apply failed
    let cell : Cube (parameters ctx.bundle stage).numVariables.val :=
      (FlatMatrixFold.index _).symm ⟨position/4,by rw [arity]; omega⟩
    let lane : Fin (parameters ctx.bundle stage).width.val := ⟨position%4,by rw [width]; omega⟩
    have flat : lane.val+4*(FlatMatrixFold.index _ cell).val = position := by
      change position%4+4*(FlatMatrixFold.index _ ((FlatMatrixFold.index _).symm ⟨position/4,_⟩)).val = position
      rw [Equiv.apply_symm_apply]
      change position%4+4*(position/4) = position
      omega
    have read (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) (root : Digest)
        (same : (linearSource layout factor).root = root) :
        entry (source ctx.bundle dummy world (run outer world).run.2 root) position =
          OriginalGoldLinearCompression.tables ctx.bundle stage reached.context world reached.radix layout dummy
            (run outer world).run.2 factor cell lane := by
      rw [← same,← flat]
      exact tables_entry ctx.bundle reached.context world reached.radix layout dummy _ factor cell lane
    obtain ⟨reconstructed,first,last⟩ := valid cell lane
    refine ⟨?_,?_,?_⟩
    · refine (read DecompositionLinear.input _ inputRoot).trans (reconstructed.trans ?_)
      rw [radixValue]
      exact Fintype.sum_equiv (finCongr geometry) _ _ (fun i => by
        rw [← read (DecompositionLinear.digit i) _ (digitRoot i)]
        rfl)
    · exact (read DecompositionLinear.firstBorrow _ (borrowRoot _)).trans first
    · refine (read DecompositionLinear.lastBorrow _ ((borrowRoot _).trans ?_)).trans last
      change _ = (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val.getD 13 dummy
      rw [show (⟨reached.radix.bound.geometry.digits.val,by omega⟩ :
        Fin (reached.radix.bound.geometry.digits.val+1)).val = 13 from geometry]
  obtain ⟨_,⟨common⟩⟩ := OriginalGoldLinearValues.radix ctx.bundle stage (Or.inr rfl) outer dummy reached.context single batch
    reached.product.progress.memory world reached.radix reached.lookup native.radix roles parent logged
  have accepted := OriginalGoldLinearCompression.checked ctx.bundle stage reached.context world reached.radix single batch
    reached.product.progress.memory reached.lookup native.radix roles
  have truthful : ∀ factor, OriginalGoldLinearCompression.received ctx.bundle stage reached.context reached.radix factor =
      common.query.query.fold (OriginalGoldLinearCompression.tables ctx.bundle stage reached.context world reached.radix layout dummy
        (run outer world).run.2 factor) := by
    intro factor
    let slot : Fin 28 := ⟨factor.val,by have := factor.isLt; omega⟩
    have claimed := ConstructedGoldPbsLinearClaims.value_fold _ _ _ (opened slot).value _
      (ConstructedGoldPbsLinearOpening.claim memory work progress computed (opened slot) (right slot))
    funext lane
    rw [fold_candidate width _ common.query common.sampled,natural_tables,rootAt factor slot rfl]
    exact congrFun claimed (Fin.cast width lane)
  have miss : OriginalGoldLinearCompression.Miss ctx.bundle stage reached.context world reached.radix layout outer dummy single common := by
    refine ⟨false,?_⟩
    intro relation member
    rw [PackedLinear.fold_residual,← funext truthful]
    exact (PackedLinear.check_iff _ _).mp accepted relation member
  have contextSafe : ¬ProgramContextTarget.Bad outer world := fun event => other (Or.inr (Or.inl event))
  have safe : ¬ProgramReceiptCoverage.Bad outer world := fun event => other (Or.inr (Or.inr (Or.inl event)))
  have collisionSafe : ¬ProgramReceiptCollision.Bad outer world := fun event => other (Or.inr (Or.inr (Or.inr event)))
  have models := ConstructedGoldPbsLinearKernel.ready outer ctx.bundle reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix logged parent roles contextSafe
  obtain ⟨stop⟩ := OriginalGoldLinearFirstZero.stopped ctx.bundle stage reached.context world reached.radix layout outer dummy single
    common miss
  obtain ⟨index,atStop,reader,_,⟨first⟩⟩ := OriginalGoldLinearFirstZero.reader ctx.bundle stage reached.context world reached.radix layout
    outer dummy single common models.2.2.2 stop
  exact ⟨first.position,⟨{
    context := reached.context
    single := single
    batch := batch
    memory := reached.product.progress.memory
    reached := reached.radix
    result := reached.lookup
    computed := native.radix
    observed := logged
    framed := parent
    roles := roles
    canonical := bits
    layout := layout
    query := common.query
    sampled := common.sampled
    stop := stop
    index := index
    reader := reader
    atStop := atStop
    first := first
    atPosition := rfl
    safe := safe
    collisionSafe := collisionSafe
    contextSafe := contextSafe }⟩⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearSplit
