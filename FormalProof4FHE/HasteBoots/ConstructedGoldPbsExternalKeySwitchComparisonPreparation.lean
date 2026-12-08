module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources assembly_bounds)
open ConstructedGoldPbsExternalRadixCost (comparison_row_bytes prepare_short)
open NativeFinalReconstructionBudget (gold_registered_lookup_prepare_log_budget gold_registered_lookup_prepare_parent_growth
  gold_radix_lookup_request_arity gold_radix_lookup_request_origin)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldPbsParameters (contextInput)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Each of the thirteen native comparison tables lists every five-bit digit
with both possible incoming borrows. Each request names three registry slots. -/
theorem request_bytes (config : NativeGoldRadixBinding.Config) (jobs : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (made : NativeGoldRadixConstruction.requests config = some jobs) (bits : config.bits = 5)
    (job : NativeLookupRequestWire.Request) (member : job ∈ jobs.val) :
    job.config.table.val.length = 64 ∧ job.sourceSlots.val.length = 3 ∧
      (NativeLookupRequestWire.configCodec.encode job.config).length ≤ 411 ∧
      (NativeLookupRequestWire.requestCodec.encode job).length ≤ 447 := by
  obtain ⟨limb,rows,slots⟩ := gold_radix_lookup_request_origin _ _ made job member
  have base : NativeGoldPbsDigits.radix config.bits = 32 := by rw [bits]; decide +kernel
  have count : job.config.table.val.length = 64 := by rw [rows,NativeGoldRadixConstruction.tableRows_length,base]
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode job.config.table.val 6 (by
    intro row h
    rw [rows] at h
    obtain ⟨digit,hit,which⟩ := List.mem_flatMap.mp h
    have small := List.mem_range.mp hit
    rw [base] at small
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl | rfl
    · exact comparison_row_bytes _ digit 0 (by omega) (Or.inl rfl)
    · exact comparison_row_bytes _ digit 1 (by omega) (Or.inr rfl))
  rw [count] at body
  have header := NativeUsizeMessage.encode_length ⟨job.config.table.val.length,job.config.table.property⟩
  have table : (NativeLookupRequestWire.tableCodec.encode job.config.table).length ≤ 393 := by
    change (NativeUsizeMessage.encode _ ++ job.config.table.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
    rw [List.length_append]; omega
  have configSize : (NativeLookupRequestWire.configCodec.encode job.config).length ≤ 411 := by
    have l := NativeUsizeMessage.encode_length job.config.logicalLength
    have rep := NativeUsizeMessage.encode_length job.config.repetitions
    rw [NativeLookupRequestWire.config_encode]
    simp only [List.length_append]; omega
  have indices := CheckedPcsMetadataSize.row_length job.sourceSlots
  rw [slots] at indices
  refine ⟨count,slots,configSize,?_⟩
  change (NativeLookupRequestWire.configCodec.encode job.config ++ NativeLookupRequestWire.rowCodec.encode job.sourceSlots).length ≤ _
  rw [List.length_append]; omega

/-- Price registration on the actual returned lookup, including failed or partial preparations. -/
theorem prepare_cost {M : Type} (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (r : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup r out) :
    let prep := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row r.assembly.registry ctx.input.helper
      r.linear.parent r.requests) w).run
    r.requests.val.length = 13 ∧ r.assembly.registry.val.length = 27 ∧ prep.2.length ≤ 79 ∧
      observationWork prep.2 ≤ 40527 ∧ prep.1.1.input.length ≤ r.linear.parent.input.length+23195 := by
  intro prep
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have input := assembly_bounds b ctx roles w r.bound origin.1 _ _ origin.2.1
  have registry := input.2.2.2.1
  have geom := NativeGoldRadixBinding.geometry_spec _ _ (NativeGoldRadixBinding.binding_origin _ _ _ _ origin.1).1
  have generated := origin.2.2.2.2.1
  obtain ⟨digits,found,num,_⟩ := NativeGoldRadixConstruction.requests_spec _ _ generated
  rw [geom.1] at found
  cases Option.some.inj found
  have jobs : r.requests.val.length = 13 := num.trans (geom.2.1.symm.trans input.1)
  have a := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  have counted := (gold_registered_lookup_prepare_log_budget r.assembly.registry ctx.input.helper r.linear.parent r.requests w 3
    (gold_radix_lookup_request_arity _ _ generated)).1
  change prep.2.length ≤ r.requests.val.length*4+r.assembly.registry.val.length at counted
  have ratio := prepare_short r.assembly.registry ctx.input.helper r.linear.parent r.requests w (by
    intro s h
    rw [a.2.2.2.1,a.2.1] at h
    rcases List.mem_append.mp h with digit | borrow
    · rw [roles.digit s digit]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
      exact roles.borrow ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b _)
    (roles.helper ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b _)
  change observationWork prep.2 ≤ 513*prep.2.length at ratio
  have sizes := request_bytes _ _ generated roles.bits
  have bytes := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.requestCodec.encode r.requests.val 447
    (fun req h => (sizes req h).2.2.2)
  have header := NativeUsizeMessage.encode_length ⟨r.requests.val.length,r.requests.property⟩
  have wire : (NativeLookupRequestWire.requestsCodec.encode r.requests).length ≤ 5820 := by
    change (NativeUsizeMessage.encode _ ++ r.requests.val.flatMap NativeLookupRequestWire.requestCodec.encode).length ≤ _
    rw [List.length_append]; omega
  have growth := gold_registered_lookup_prepare_parent_growth r.assembly.registry ctx.input.helper r.linear.parent r.requests w 3 411
    (fun req h => ⟨gold_radix_lookup_request_arity _ _ generated req h,(sizes req h).2.2.1⟩)
  change prep.1.1.input.length ≤ r.linear.parent.input.length+_+256+r.requests.val.length*1051+128*r.assembly.registry.val.length at growth
  refine ⟨jobs,registry,by omega,by omega,by omega⟩

/-- Once the retained comparison proof has passed its shape check, the
multiplicity frames and child fork have bounded size before any field draw. -/
theorem fork_cost {M : Type} (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (r : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup r out)
    (geometry : NativeSharedLookupPreflight.Output) :
    let l := NativeGoldRadixProgram.lookupContext ctx r
    let prep := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run
    prep.1.2.map Prod.fst = some geometry →
    NativeSharedLookupProofShape.Accepted (l.registry.val.map NativeSharedLookupParent.Oracle.geometry)
      (List.ofFn (NativeSharedLookupParent.models l.requests)) geometry l.proof.helperOpenings.val.length l.proof.values →
    let fork := (run (NativeSharedLookupChild.start prep.1.1 l.proof.multiplicities) w).run
    l.proof.values.roots.length = 13*ctx.input.config.repetitions.val ∧
      (NativeLookupMultiplicityWire.grouped l.proof.multiplicities).length ≤ 7614 ∧
      (prep.2++fork.2).length ≤ 86 ∧ observationWork (prep.2++fork.2) ≤ 4*l.parent.input.length+202898 ∧
      fork.1.1.parent.input.length ≤ l.parent.input.length+39557 ∧ fork.1.2.input.length ≤ 2048 := by
  intro l prep registered accepted fork
  have budget := prepare_cost b ctx roles single batch mem w r out ran
  have prepared : prep.1.1.input.length ≤ l.parent.input.length+23195 := budget.2.2.2.2
  have charges : prep.2.length ≤ 79 ∧ observationWork prep.2 ≤ 40527 := ⟨budget.2.2.1,budget.2.2.2.1⟩
  have generated := (NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran).2.2.2.2.1
  obtain ⟨⟨g,metadata⟩,status,rfl⟩ := Option.map_eq_some_iff.mp registered
  have prepAt := (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ status).2.2
  have numeric := NativeSharedLookupParent.preflight_numeric _ _ _ _ _ _ _ prepAt
  have reps := (NativeSharedLookupPreflight.preflight_spec _ _ _ _ numeric).repetitions
  obtain ⟨digits,_,n,related⟩ := NativeGoldRadixConstruction.requests_spec _ _ generated
  have total := NativeGoldRadixChildFrames.sum_repetitions _ _ related
  rw [List.length_range,←n] at total
  change g.repetitions.val = ((r.requests.val.map NativeLookupRequestWire.Request.toModel).map _).sum at reps
  simp only [List.map_map] at reps
  change g.repetitions.val = (r.requests.val.map (fun j => j.config.repetitions.val)).sum at reps
  have roots := accepted.roots.trans (reps.trans total)
  rw [budget.1] at roots
  let jobs := List.ofFn (NativeSharedLookupParent.models l.requests)
  have size : jobs.length = 13 := by simp only [jobs,List.length_ofFn]; exact budget.1
  have tables (j) (member : j ∈ jobs) : j.table.length = 64 := by
    change j ∈ List.ofFn (NativeSharedLookupParent.models r.requests) at member
    rw [NativeSharedLookupParent.models_list] at member
    obtain ⟨req,h,rfl⟩ := List.mem_map.mp member
    change (req.config.table.val.map Subtype.val).length = 64
    rw [List.length_map]; exact (request_bytes _ _ generated roles.bits _ h).1
  have paired := accepted.multiplicities
  change List.Forall₂ (fun row (j : NativeSharedLookupStatement.Request) => row.length = j.table.length)
    (l.proof.multiplicities.groups.val.map Subtype.val) jobs at paired
  have num := paired.length_eq
  rw [List.length_map,size] at num
  have bytes := NativeLookupCheckedMessageBounds.table_length l.proof.multiplicities.groups 64 (by
    intro row h
    have h' := List.mem_map_of_mem (f := Subtype.val) h
    obtain ⟨idx,atRow⟩ := List.get_of_mem h'
    have valid : idx.val < jobs.length := paired.length_eq ▸ idx.isLt
    have eq := paired.get idx.isLt valid
    rw [atRow,tables _ (List.get_mem ..)] at eq
    exact eq.le)
  change (NativeLookupMultiplicityWire.grouped l.proof.multiplicities).length ≤ 9+(9+9*64)*_ at bytes
  have grouped : (NativeLookupMultiplicityWire.grouped l.proof.multiplicities).length ≤ 7614 := by rw [num] at bytes; exact bytes
  have flattened := SharedProofSerializationDomain.flattened_le_grouped l.proof.multiplicities
  have ready : (NativeSharedLookupChild.prepare prep.1.1 l.proof.multiplicities).input.length ≤ l.parent.input.length+38533 := by
    rw [NativeSharedLookupChild.prepare_input]
    simp only [List.length_append,TranscriptFrame.encode_length]
    have labels : NativeSharedLookupChild.groupedLabel.length+NativeSharedLookupChild.flatLabel.length = 67 := by decide +kernel
    omega
  have start := NativeFinalReconstructionBudget.gold_lookup_child_start_input_work_budget prep.1.1 l.proof.multiplicities w _ ready
  change (fork.2.length ≤ 7 ∧ ClosedByteMachineRootBudget.inputWork fork.2 ≤ 4*(l.parent.input.length+38533)+8192) ∧
    fork.1.1.parent.input.length ≤ l.parent.input.length+38533+1024 ∧ fork.1.2.input.length ≤ 2048 at start
  rw [List.length_append,ConstructedGoldPbsExternalRadixCost.join]
  change _ ∧ _ ∧ _ ∧ observationWork prep.2+(fork.2.length+ClosedByteMachineRootBudget.inputWork fork.2) ≤ _ ∧ _
  exact ⟨roots,grouped,by omega,by omega,start.2.1,start.2.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation
