module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixRoots
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixTables
open ConstructedGoldPbsRadixSplit (entry)
open ConstructedGoldPbsBlindSplit (table contextDigest)
open ConstructedGoldNativeOpening (publicCube)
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
  ⟨ctx.runtime.tables,parameters bundle .coefficients,ctx.parent,dummy,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,
    ⟨⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩,⟨[],Nat.two_pow_pos 64⟩⟩,0⟩

/-- A radix factor table of the main coefficient stage reads the flat
candidate table of its linear registry root at `lane+4*cell`. -/
theorem tables_entry {Memory : Type} (bundle : Bundle) (ctx : NativeGoldRadixProgram.Context) {world : World}
    {reached : NativeGoldRadixProgram.Reached Memory} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle .coefficients))
    (spec : Spec ctx reached) (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+2)) (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding)) :
    OriginalGoldRadixSources.tables bundle .coefficients ctx origin roles spec dummy history factor cell lane =
      entry (table bundle dummy history (contextDigest bundle world,(linearSource spec factor).root) 4)
        (lane.val+4*(FlatMatrixFold.index body.sourceVariables cell).val) := by
  have positive : 0 < reached.assembly.registry.val.length := by
    rw [spec.registryCount]
    omega
  have padding := OriginalGoldLookupFactors.padding_eq_one bundle .coefficients (lookupContext ctx reached) origin roles (Or.inl rfl)
  have rows := OriginalGoldLookupFactors.source_rows bundle .coefficients (lookupContext ctx reached) origin roles ⟨0,positive⟩
  have width := OriginalGoldLookupFactors.source_width bundle .coefficients (lookupContext ctx reached) origin roles ⟨0,positive⟩
  obtain ⟨other,address⟩ : ∃ other : Cube (parameters bundle .coefficients).numVariables.val,
      (FlatMatrixFold.index _ other).val = (FlatMatrixFold.index _ cell).val := by
    refine ⟨(FlatMatrixFold.index _).symm ⟨(FlatMatrixFold.index _ cell).val,by rw [rows]; exact (FlatMatrixFold.index _ cell).isLt⟩,?_⟩
    rw [Equiv.apply_symm_apply]
  have same := ConstructedGoldNativeSource.same_address bundle .coefficients dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle .coefficients)))
    (linearSource spec factor).root history other cell address
  have small : lane.val < 4 := by
    have := lane.isLt
    omega
  unfold contextDigest
  have key (p : _) : NativeGoldPbsParameters.contextInput p = GoldContextInput.bytes p := by
    unfold NativeGoldPbsParameters.contextInput
    simp [GoldContextInput.input_eq]
  rw [key,← NativeGoldAccumulatorArithmeticMiss.natural_main bundle (reference bundle ctx dummy),
    ConstructedGoldNativeSource.publicCube_eq_logical,← address]
  refine Eq.trans ?_ (natural_entry _ other lane.val small (Nat.lt_of_lt_of_eq lane.isLt width.symm)).symm
  unfold OriginalGoldRadixSources.tables
  rw [← same]
  rfl

theorem natural_linear {M : Type} (bundle : Bundle) (world : World) (r : NativeGoldPbsRadixLoop.Receipt M)
    (runtime : NativeGoldRadixProgram.Runtime) (dummy : Digest) (history : List Observation)
    (spec : Spec (r.call.context runtime r.before) r.reached) (factor : Fin (2*r.reached.bound.geometry.digits.val+2)) :
    natural (OriginalGoldLinearCompression.tables bundle .coefficients (r.call.context runtime r.before) world r.reached spec
      dummy history factor) 4 = ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r factor.val := by
  let c := r.call.context runtime r.before
  have atRoot : r.reached.assembly.linear.val[factor.val]? = some (linearSource spec factor) := List.getElem?_eq_getElem _
  unfold ConstructedGoldPbsBlindRadixRoots.word ConstructedGoldPbsBlindRadixRoots.roots ConstructedGoldPbsBlindSplit.rootTable contextDigest
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,atRoot]
  simp only [Option.map_some,Option.getD_some]
  have key (p : _) : NativeGoldPbsParameters.contextInput p = GoldContextInput.bytes p := by
    unfold NativeGoldPbsParameters.contextInput
    simp [GoldContextInput.input_eq]
  rw [key,←NativeGoldAccumulatorArithmeticMiss.natural_main bundle (reference bundle c dummy),ConstructedGoldNativeSource.publicCube_eq_logical]
  rfl

theorem linear_failure {M : Type} (bundle : Bundle) (world : World) (r : NativeGoldPbsRadixLoop.Receipt M)
    (runtime : NativeGoldRadixProgram.Runtime) (dummy : Digest) (history : List Observation)
    (count : r.reached.bound.geometry.digits.val = 8) (bits : r.call.input.config.bits = 8)
    (full : r.call.input.config.logicalLength.val = 2^21)
    (position : ℕ) (activeAt : position < r.call.input.config.logicalLength.val)
    (bad : let read := ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r
      ¬ConstructedGoldPbsBlindRadixSplit.Reconstructed (read 0) (fun i => read (1+i.val)) (fun i => read (9+i.val)) position)
    (spec : Spec (r.call.context runtime r.before) r.reached) :
    let c := r.call.context runtime r.before
    ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix c.input.config.bits : Goldilocks)
      (OriginalGoldLinearCompression.tables bundle .coefficients c world r.reached spec dummy history) := by
  intro c valid
  apply bad
  have inside : position < 2^21 := full ▸ activeAt
  have arity : (parameters bundle .coefficients).numVariables.val = 19 := (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1
  have width : (parameters bundle .coefficients).width.val = 4 := (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).2.1
  let cell : Cube (parameters bundle .coefficients).numVariables.val := (FlatMatrixFold.index _).symm ⟨position/4,by rw [arity]; omega⟩
  let lane : Fin (parameters bundle .coefficients).width.val := ⟨position%4,by rw [width]; omega⟩
  have flat : lane.val+4*(FlatMatrixFold.index _ cell).val = position := by
    simp only [lane,cell,Equiv.apply_symm_apply]
    omega
  let read := ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r
  have atFactor (f : Fin (2*r.reached.bound.geometry.digits.val+2)) :
      OriginalGoldLinearCompression.tables bundle .coefficients c world r.reached spec dummy history f cell lane =
        entry (read f.val) position := by
    unfold read
    rw [←natural_linear bundle world r runtime dummy history spec f,←flat]
    exact (natural_entry _ cell lane.val (width ▸ lane.isLt) lane.isLt).symm
  obtain ⟨eq,first,last⟩ := valid cell lane
  rw [atFactor] at eq first last
  have radix : (NativeGoldPbsDigits.radix c.input.config.bits : Goldilocks) = 256 := by
    change (NativeGoldPbsDigits.radix r.call.input.config.bits : Goldilocks) = _
    rw [bits]; rfl
  refine ⟨eq.trans ?_,?_,?_⟩
  · rw [radix]
    exact Fintype.sum_equiv (finCongr count) _ _ (fun j => by rw [atFactor]; change _ * entry (read (j.val+1)) position = _ * entry (read (1+j.val)) position; rw [Nat.add_comm 1]; rfl)
  · change entry (read (9+0)) position = 0
    change entry (read (r.reached.bound.geometry.digits.val+1+0)) position = 0 at first
    rwa [count] at first
  · change entry (read (9+8)) position = 0
    change entry (read (r.reached.bound.geometry.digits.val+1+r.reached.bound.geometry.digits.val)) position = 0 at last
    rwa [count] at last

set_option maxHeartbeats 800000 in
theorem nonmember {M : Type} (bundle : Bundle) (world : World) (r : NativeGoldPbsRadixLoop.Receipt M)
    (runtime : NativeGoldRadixProgram.Runtime) (dummy : Digest) (history : List Observation)
    (count : r.reached.bound.geometry.digits.val = 8) (bits : r.call.input.config.bits = 8)
    (full : r.call.input.config.logicalLength.val = 2^21)
    (position : ℕ) (activeAt : position < r.call.input.config.logicalLength.val) (limb : Fin 8)
    (bad : ¬ConstructedGoldPbsBlindRadixSplit.Member
      (fun j => ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r (1+j.val))
      (fun j => ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r (9+j.val)) limb position)
    (spec : Spec (r.call.context runtime r.before) r.reached)
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext (r.call.context runtime r.before) r.reached) world r.completed.prepared.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform r.reached.assembly.registry (parameters bundle .coefficients))
    (helper : (lookupContext (r.call.context runtime r.before) r.reached).helper = parameters bundle .helper)
    (covered : NativeGoldRadixComparisonOrigin.Covered (r.call.context runtime r.before) world r.reached r.completed.prepared.body) :
    ∃ index, ∃ job : LookupExecutionJob.Job origin index, (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember (⟨origin,roles,helper,index,job⟩ :
        OriginalGoldLookupInitial.Job bundle .coefficients .helper (Or.inl rfl) _ world r.completed.prepared.body) dummy history := by
  let c := r.call.context runtime r.before
  have positive : 0 < r.reached.assembly.registry.val.length := by rw [spec.registryCount]; omega
  have padding := OriginalGoldLookupFactors.padding_eq_one bundle .coefficients (lookupContext c r.reached) origin roles (Or.inl rfl)
  have rows := OriginalGoldLookupFactors.source_rows bundle .coefficients (lookupContext c r.reached) origin roles ⟨0,positive⟩
  have arity : (parameters bundle .coefficients).numVariables.val = 19 := (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1
  have four : 3+origin.padding = 4 := by omega
  have inside : position < 2^21 := full ▸ activeAt
  let cell : Cube r.completed.prepared.body.sourceVariables :=
    (FlatMatrixFold.index _).symm ⟨position/4,by rw [←rows,arity]; omega⟩
  let lane : Fin (3+origin.padding) := ⟨position%4,by omega⟩
  have address : (FlatMatrixFold.index _ cell).val = position/4 := by simp only [cell,Equiv.apply_symm_apply]
  have flat : lane.val+4*(FlatMatrixFold.index _ cell).val = position := by
    change position%4+4*_=_
    rw [address]
    omega
  have active : lane.val+(3+origin.padding)*(FlatMatrixFold.index _ cell).val < c.input.config.logicalLength.val := by
    rw [show (3+origin.padding)*(FlatMatrixFold.index _ cell).val = 4*(FlatMatrixFold.index _ cell).val by rw [four],flat]
    exact activeAt
  let native : Fin r.reached.bound.geometry.digits.val := Fin.cast count.symm limb
  have read (factor : Fin (2*r.reached.bound.geometry.digits.val+2)) :
      OriginalGoldRadixSources.tables bundle .coefficients c origin roles spec dummy history factor cell lane =
      entry (ConstructedGoldPbsBlindRadixRoots.word bundle dummy world history r factor.val) position := by
    rw [tables_entry,flat]
    have atSource : r.reached.assembly.linear.val[factor.val]? = some (linearSource spec factor) :=
      List.getElem?_eq_getElem _
    unfold ConstructedGoldPbsBlindRadixRoots.word ConstructedGoldPbsBlindSplit.rootTable ConstructedGoldPbsBlindRadixRoots.roots
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,atSource]
    rfl
  have outside : RadixLookupSources.tuple (OriginalGoldRadixSources.tables bundle .coefficients c origin roles spec dummy history)
      native cell lane ∉ RadixCanonicity.table goldilocksModulus (NativeGoldPbsDigits.radix c.input.config.bits)
        (RadixCanonicity.modulusDigit goldilocksModulus (NativeGoldPbsDigits.radix c.input.config.bits) native.val) := by
    have rad : NativeGoldPbsDigits.radix c.input.config.bits = 256 := by change NativeGoldPbsDigits.radix r.call.input.config.bits = _; rw [bits]; rfl
    unfold RadixLookupSources.tuple
    rw [rad,read,read,read]
    simp only [DecompositionLinear.digit,DecompositionLinear.borrow,count,Fin.val_castSucc,Fin.val_succ]
    change ¬ConstructedGoldPbsBlindRadixSplit.Member _ _ _ _ at bad
    unfold ConstructedGoldPbsBlindRadixSplit.Member at bad
    dsimp only at bad
    rw [Nat.add_comm 1 limb.val] at bad
    exact bad
  exact OriginalGoldRadixSources.comparison_failure bundle .coefficients c origin roles spec (Or.inl rfl) helper covered
    dummy history cell lane active ⟨native,outside⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixTables
