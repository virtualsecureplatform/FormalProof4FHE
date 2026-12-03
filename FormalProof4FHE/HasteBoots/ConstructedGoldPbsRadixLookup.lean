module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
public import FormalProof4FHE.HasteBoots.OriginalGoldRadixSources
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
@[expose] public section

/-! The comparison-lookup event `ConstructedGoldPbsRadixSplit.WrongLookup` of
the final key-switch radix stage, on the candidate tables of the committed
coefficient and borrow roots, is a nonmembership event of an original lookup
job of the accepted run.

Claimed: the radix factor tables `OriginalGoldRadixSources.tables` of the
final-coefficient stage are the flat width-4 candidate tables of the linear
registry roots (`tables_entry`); an accepted standard-entry run has a native
lookup origin for its final radix stage (`origin`), its lookup helper is the
final-helper parameter object (`same_helper`), and its radix stage has thirteen
digits (`digits`); for any default root, any history and any native origin,
`WrongLookup` yields a repetition-0 original job with
`OriginalGoldLookupMembership.Nonmember` (`nonmember`, `nonmember_origin`).
No repetition budget is assumed.

Not claimed: any probability bound; any consequence of `Nonmember` (healing,
coverage or the equality, compression and reciprocal misses); any statement
about `WrongInput` or `WrongReconstruction`. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixLookup
open ConstructedGoldPbsRadixSplit (entry source sources Member WrongLookup)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldRadixProgram (lookupContext)
open NativeGoldRadixLayout (Spec linearSource)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
open MatrixFold (Cube)
noncomputable section

private theorem natural_entry {n w : ℕ} (cube : Cube n → Fin w → Goldilocks) (cell : Cube n) (lane : ℕ)
    (small : lane < 4) (wide : lane < w) :
    entry (natural cube 4) (lane+4*(FlatMatrixFold.index n cell).val) = cube cell ⟨lane,wide⟩ := by
  have quotient : (lane+4*(FlatMatrixFold.index n cell).val)/4 = (FlatMatrixFold.index n cell).val := by omega
  have remainder : (lane+4*(FlatMatrixFold.index n cell).val)%4 = lane := by omega
  unfold entry natural
  rw [dite_eq_left ⟨by rw [quotient]; exact (FlatMatrixFold.index n cell).isLt,by change _%4 < w; rw [remainder]; exact wide⟩]
  congr 1
  · apply (FlatMatrixFold.index n).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact quotient
  · exact Fin.ext remainder

private def reference (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) (dummy : Digest) : NativeGoldBatchPcsProgram.Context :=
  ⟨ctx.runtime.tables,parameters bundle .finalCoefficients,ctx.parent,dummy,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,
    ⟨⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩⟩,0⟩

/-- A radix factor table of the final-coefficient stage reads the flat
candidate table of its linear registry root at `lane+4*cell`. -/
theorem tables_entry {Memory : Type} (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) {world : World}
    {reached : NativeGoldRadixProgram.Reached Memory} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle .finalCoefficients))
    (spec : Spec ctx reached) (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+2)) (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding)) :
    OriginalGoldRadixSources.tables bundle .finalCoefficients ctx origin roles spec dummy history factor cell lane =
      entry (source bundle dummy world history (linearSource spec factor).root)
        (lane.val+4*(FlatMatrixFold.index body.sourceVariables cell).val) := by
  have positive : 0 < reached.assembly.registry.val.length := by
    rw [spec.registryCount]
    omega
  have padding := OriginalGoldLookupFactors.padding_eq_one bundle .finalCoefficients (lookupContext ctx reached) origin roles (Or.inr rfl)
  have rows := OriginalGoldLookupFactors.source_rows bundle .finalCoefficients (lookupContext ctx reached) origin roles ⟨0,positive⟩
  have width := OriginalGoldLookupFactors.source_width bundle .finalCoefficients (lookupContext ctx reached) origin roles ⟨0,positive⟩
  obtain ⟨other,address⟩ : ∃ other : Cube (parameters bundle .finalCoefficients).numVariables.val,
      (FlatMatrixFold.index _ other).val = (FlatMatrixFold.index _ cell).val := by
    refine ⟨(FlatMatrixFold.index _).symm ⟨(FlatMatrixFold.index _ cell).val,by rw [rows]; exact (FlatMatrixFold.index _ cell).isLt⟩,?_⟩
    rw [Equiv.apply_symm_apply]
  have same := ConstructedGoldNativeSource.same_address bundle .finalCoefficients dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle .finalCoefficients)))
    (linearSource spec factor).root history other cell address
  have small : lane.val < 4 := by
    have := lane.isLt
    omega
  unfold source
  rw [← ConstructedGoldPbsNttOpenings.natural_public bundle (reference bundle ctx dummy),
    ConstructedGoldNativeSource.publicCube_eq_logical,← address]
  refine Eq.trans ?_ (natural_entry _ other lane.val small (Nat.lt_of_lt_of_eq lane.isLt width.symm)).symm
  unfold OriginalGoldRadixSources.tables
  rw [← same]
  rfl

private theorem digit_root (first : Oracle Stored) (pp : NativeBrakedownContext.Parameters Stored) (roots : List Digest)
    (count : ℕ) (rest : List (Oracle Stored)) (dummy : Digest) (i : ℕ) (value : Oracle Stored)
    (length : ((roots.map (fun root => (⟨pp,root⟩ : Oracle Stored))).take count).length = count) (small : i < count)
    (found : (first :: ((roots.map (fun root => (⟨pp,root⟩ : Oracle Stored))).take count ++ rest))[i+1]? = some value) :
    value.root = roots.getD i dummy := by
  rw [List.getElem?_cons_succ,List.getElem?_append_left (by rw [length]; exact small),List.getElem?_take,
    ite_eq_left small,List.getElem?_map] at found
  rw [List.getD_eq_getElem?_getD]
  cases at_i : roots[i]? with
  | none =>
      rw [at_i] at found
      cases found
  | some root =>
      rw [at_i] at found
      cases Option.some.inj found
      rfl

private theorem borrow_root (first : Oracle Stored) (digits : List (Oracle Stored)) (pp : NativeBrakedownContext.Parameters Stored)
    (roots : List Digest) (count : ℕ) (dummy : Digest) (i : ℕ) (value : Oracle Stored) (length : digits.length = count)
    (found : (first :: (digits ++ roots.map (fun root => (⟨pp,root⟩ : Oracle Stored))))[count+i+1]? = some value) :
    value.root = roots.getD i dummy := by
  rw [List.getElem?_cons_succ,List.getElem?_append_right (by rw [length]; omega),
    show count+i-digits.length = i by rw [length]; omega,List.getElem?_map] at found
  rw [List.getD_eq_getElem?_getD]
  cases at_i : roots[i]? with
  | none =>
      rw [at_i] at found
      cases found
  | some root =>
      rw [at_i] at found
      cases Option.some.inj found
      rfl

variable {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))

include computed

/-- The lookup helper of the final radix stage is the final-helper parameter object. -/
theorem same_helper : (lookupContext reached.context reached.radix).helper = parameters ctx.bundle .finalHelper := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context native.context
  exact context.2.2.2.2.1.trans rfl

/-- The final radix stage has thirteen digits. -/
theorem digits : reached.radix.bound.geometry.digits.val = 13 := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context native.context
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext (original ctx) prior).front ctx.single ctx.batch
    prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBinding.binding_origin _ _ world reached.product.front.bound front.bound
  obtain ⟨config,configAt,counted,_⟩ := NativeGoldKeySwitchWire.digits_spec _ _ bound.2.1
  have same : config = reached.context.input.config := Option.some.inj (configAt.symm.trans context.1)
  subst same
  have spec := (NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).2.1
  rw [Option.some.inj (spec.counted.symm.trans counted)]
  exact ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed

/-- Native lookup origin of the final radix stage of an accepted run. -/
theorem origin :
    Nonempty (AllocatedLookupIdentity.NativeOrigin (lookupContext reached.context reached.radix) world reached.completed.prepared.body) := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have phase : reached.lookup.phase =
      .batches reached.completed.prepared reached.completed.sources (.verification (.done reached.completed.batches)) := by
    have done := native.completed
    unfold NativeGoldRadixProgram.completion at done
    split at done
    · rename_i prepared sources batches at_phase
      rw [← Option.some.inj done]
      exact at_phase
    · cases done
  exact ⟨OriginalGoldLookupScalarTerminals.origin (lookupContext reached.context reached.radix) ctx.single ctx.batch
    reached.radix.linear.memory world reached.completed.prepared reached.completed.sources reached.completed.batches
    (by rw [radix.2.2.2.2.2]; exact phase)⟩

/-- A failed comparison lookup on the candidate tables of the committed
coefficient and borrow roots is a nonmembership event of a repetition-0
original lookup job of the final radix stage. -/
theorem nonmember (dummy : Digest) (history : List Observation)
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext reached.context reached.radix) world reached.completed.prepared.body)
    (wrong : WrongLookup ctx.bundle dummy world history (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) :
    ∃ (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform (lookupContext reached.context reached.radix).registry
        (parameters ctx.bundle .finalCoefficients))
      (sameHelper : (lookupContext reached.context reached.radix).helper = parameters ctx.bundle .finalHelper)
      (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index),
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl)
          (lookupContext reached.context reached.radix) world reached.completed.prepared.body) dummy history := by
  obtain ⟨position,inside,limb,bad⟩ := wrong
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context native.context
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have assembled := NativeGoldRadixConstruction.assemble_spec reached.context.input reached.radix.bound reached.context.proof.borrowRoots
    reached.radix.assembly radix.2.1
  have bound := NativeGoldRadixBinding.binding_origin reached.context.parent reached.context.input world reached.radix.bound radix.1
  have geometry := NativeGoldRadixBinding.geometry_spec reached.context.input reached.radix.bound.geometry bound.1
  have spec := (NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).2.1
  have covered := (NativeGoldRadixComparisonOrigin.initialized_standard ctx memory world prior reached work progress computed).2
  have roles := (ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed).2
  have bits := (ConstructedGoldClassicalLinearStoppingBound.canonical ctx memory world prior reached work progress computed).2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions (original ctx) memory world prior reached work progress computed
  have sameHelper := same_helper ctx memory world prior reached work progress computed
  have count := digits ctx memory world prior reached work progress computed
  have frontCount := ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed
  have length : reached.context.input.config.logicalLength.val = 2*1024 := by
    obtain ⟨checked,checkedAt,same⟩ := Option.map_eq_some_iff.mp context.1
    rw [← same,← dimensions.1]
    exact NativeGoldPbsValidation.checked_spec _ _ checkedAt
  have radixValue : NativeGoldPbsDigits.radix reached.context.input.config.bits = 32 := by
    rw [bits]
    rfl
  have positive : 0 < reached.radix.assembly.registry.val.length := by
    rw [spec.registryCount]
    omega
  have padding := OriginalGoldLookupFactors.padding_eq_one ctx.bundle .finalCoefficients (lookupContext reached.context reached.radix)
    origin roles (Or.inr rfl)
  have rows := OriginalGoldLookupFactors.source_rows ctx.bundle .finalCoefficients (lookupContext reached.context reached.radix)
    origin roles ⟨0,positive⟩
  have arity : (parameters ctx.bundle .finalCoefficients).numVariables.val = 9 :=
    (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients).1
  have four : 3+origin.padding = 4 := by omega
  obtain ⟨cell,address⟩ : ∃ cell : Cube reached.completed.prepared.body.sourceVariables,
      (FlatMatrixFold.index _ cell).val = position/4 := by
    refine ⟨(FlatMatrixFold.index _).symm ⟨position/4,by rw [← rows,arity]; omega⟩,?_⟩
    rw [Equiv.apply_symm_apply]
  obtain ⟨lane,laneValue⟩ : ∃ lane : Fin (3+origin.padding), lane.val = position%4 :=
    ⟨⟨position%4,by omega⟩,rfl⟩
  have flat : lane.val+4*(FlatMatrixFold.index _ cell).val = position := by
    rw [laneValue,address]
    omega
  have active : lane.val+(3+origin.padding)*(FlatMatrixFold.index _ cell).val < reached.context.input.config.logicalLength.val := by
    have product : (3+origin.padding)*(FlatMatrixFold.index _ cell).val = 4*(FlatMatrixFold.index _ cell).val := by
      rw [four]
    rw [product,flat,length]
    exact inside
  have linear : reached.radix.assembly.linear.val = reached.context.input.source ::
      ((((nativeContext (original ctx) prior).front.input.proof.coefficients.val.map
          (fun root => (⟨(nativeContext (original ctx) prior).front.input.parameters 0,root⟩ : Oracle Stored))).take
            reached.product.front.bound.digits.val) ++
        (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val.map
          (fun root => (⟨reached.context.input.borrow,root⟩ : Oracle Stored))) := by
    rw [assembled.2.2.1,assembled.2.1,context.2.2.2.2.2.1,context.2.2.2.2.2.2.2]
    rfl
  have taken : (((nativeContext (original ctx) prior).front.input.proof.coefficients.val.map
      (fun root => (⟨(nativeContext (original ctx) prior).front.input.parameters 0,root⟩ : Oracle Stored))).take
        reached.product.front.bound.digits.val).length = reached.product.front.bound.digits.val := by
    have stored := geometry.2.1
    rw [context.2.2.2.2.2.1,count,← frontCount] at stored
    exact stored
  have found (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) :
      reached.radix.assembly.linear.val[factor.val]? = some (linearSource spec factor) := by
    unfold linearSource
    rw [List.get_eq_getElem]
    exact List.getElem?_eq_getElem _
  have digitRoot (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) (i : ℕ) (small : i < 13)
      (value : factor.val = i+1) :
      (linearSource spec factor).root = (nativeContext (original ctx) prior).front.input.proof.coefficients.val.getD i dummy := by
    have at_factor := found factor
    rw [value,linear] at at_factor
    exact digit_root _ _ _ _ _ dummy i _ taken (by rw [frontCount]; exact small) at_factor
  have borrowRoot (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) (i : ℕ)
      (value : factor.val = reached.product.front.bound.digits.val+i+1) :
      (linearSource spec factor).root =
        (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val.getD i dummy := by
    have at_factor := found factor
    rw [value,linear] at at_factor
    exact borrow_root _ _ _ _ _ dummy i _ taken at_factor
  have read (factor : Fin (2*reached.radix.bound.geometry.digits.val+2)) :
      OriginalGoldRadixSources.tables ctx.bundle .finalCoefficients reached.context origin roles spec dummy history factor cell lane =
        entry (source ctx.bundle dummy world history (linearSource spec factor).root) position := by
    rw [tables_entry,flat]
  let native_limb : Fin reached.radix.bound.geometry.digits.val := Fin.cast count.symm limb
  have small := limb.isLt
  have triple : RadixLookupSources.tuple
      (OriginalGoldRadixSources.tables ctx.bundle .finalCoefficients reached.context origin roles spec dummy history) native_limb cell lane =
      ![entry (sources ctx.bundle dummy world history (nativeContext (original ctx) prior).front.input.proof.coefficients.val limb) position,
        entry (sources ctx.bundle dummy world history
          (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val limb.castSucc) position,
        entry (sources ctx.bundle dummy world history
          (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val limb.succ) position] := by
    unfold RadixLookupSources.tuple
    rw [read,read,read,digitRoot _ limb.val small rfl,
      borrowRoot (DecompositionLinear.borrow native_limb.castSucc) limb.val
        (by change reached.radix.bound.geometry.digits.val+1+limb.val = _; omega),
      borrowRoot (DecompositionLinear.borrow native_limb.succ) (limb.val+1)
        (by change reached.radix.bound.geometry.digits.val+1+(limb.val+1) = _; omega)]
    rfl
  have outside : RadixLookupSources.tuple
      (OriginalGoldRadixSources.tables ctx.bundle .finalCoefficients reached.context origin roles spec dummy history) native_limb cell lane ∉
      RadixCanonicity.table goldilocksModulus (NativeGoldPbsDigits.radix reached.context.input.config.bits)
        (RadixCanonicity.modulusDigit goldilocksModulus (NativeGoldPbsDigits.radix reached.context.input.config.bits) native_limb.val) := by
    rw [radixValue,triple]
    exact bad
  obtain ⟨index,job,repetition,failed⟩ := OriginalGoldRadixSources.comparison_failure ctx.bundle .finalCoefficients reached.context
    origin roles spec (Or.inr rfl) sameHelper covered dummy history cell lane active ⟨native_limb,outside⟩
  exact ⟨roles,sameHelper,index,job,repetition,failed⟩

/-- `nonmember` with the native origin recovered from the accepted run. -/
theorem nonmember_origin (dummy : Digest) (history : List Observation)
    (wrong : WrongLookup ctx.bundle dummy world history (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) :
    ∃ (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext reached.context reached.radix) world reached.completed.prepared.body)
      (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform (lookupContext reached.context reached.radix).registry
        (parameters ctx.bundle .finalCoefficients))
      (sameHelper : (lookupContext reached.context reached.radix).helper = parameters ctx.bundle .finalHelper)
      (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index),
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl)
          (lookupContext reached.context reached.radix) world reached.completed.prepared.body) dummy history := by
  obtain ⟨origin⟩ := origin ctx memory world prior reached work progress computed
  exact ⟨origin,nonmember ctx memory world prior reached work progress computed dummy history origin wrong⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixLookup
