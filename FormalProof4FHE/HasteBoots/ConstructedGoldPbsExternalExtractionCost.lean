module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionCost
open NativeGoldKeySwitchExtraction (Context shape afterZero program)
open NativeGoldPackedShape (Shape shapeCodec)
open NativeGoldSingleZeroVerifier (execute steps initial)
open ConstructedGoldPbsExternalZeroGrowth
open ConstructedGoldPbsExternalOpeningCost (width_four_price single_opening_count safe_of_subset)
open ConstructedGoldPbsExternalOpeningVolume (calibrated_single_volume invalid_single_log)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ClassicalGoldRoleBundle (Bundle parameters)
open OracleProgram (run)
open InputIndexedOracle (World)
noncomputable section

private def extractionShape : Shape := ⟨9,4,3,
  ⟨[(1,⟨[0,1],by decide⟩),(NativeGoldArithmetic.neg 1,⟨[2],by decide⟩)],by decide⟩⟩

private theorem shape_eq (ctx : Context) (b : Bundle) (role : ctx.input.parameters 0 = parameters b .finalInput) :
    shape ctx = extractionShape := by
  have geom := ClassicalGoldRoleBundle.stage_geometry b .finalInput
  unfold shape NativeGoldMonomialWire.productShape extractionShape
  rw [role,show (parameters b .finalInput).numVariables = 9 from Fin.ext geom.1,
    show (parameters b .finalInput).width = 4 from Fin.ext geom.2.1]

private theorem zero_price (ctx : Context) (b : Bundle) (role : ctx.input.parameters 0 = parameters b .finalInput) (w : World) :
    let proof := ctx.input.proof.extraction.zero
    let alg := execute (shape ctx) proof ctx.zeroFuel (initial ctx.parent (shape ctx) proof) w
    let cap := ctx.parent.input.length+45*((NativeGoldPackedZeroWire.instanceCodec.encode proof).length+296)
    alg.1.inner.state.transcript.input.length ≤ cap ∧
      (¬Slow alg.2 w → alg.2.length ≤ 3957 ∧ observationWork alg.2 ≤ 3957*(cap+166)) := by
  intro proof alg cap
  have priced := prices_from_encoding extractionShape proof (fun u room first rows =>
    prices_of_sizes extractionShape proof (by decide +kernel) rfl (by decide +kernel) u room first rows)
  dsimp only [alg]
  rw [shape_eq ctx b role]
  exact ⟨growth_from_prices_le extractionShape proof (by decide) priced ctx.parent ctx.zeroFuel w,
    ConstructedGoldPbsExternalZeroCost.cost_from_prices_le extractionShape proof ctx.parent w ctx.zeroFuel priced (by decide) rfl⟩

set_option maxRecDepth 4096 in
private theorem opening_cost {M : Type} (ctx : NativeGoldPcsExecution.Context) (b : Bundle)
    (role : ctx.parameters = parameters b .finalInput) (single : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (fuel : ℕ) (mem : M) (w : World) :
    let log := (run (NativeGoldPcsProgram.program ctx single fuel mem) w).run.2
    let B := (NativeGoldPcsOpening.codec.encode ctx.opening).length
    ¬Slow log w → log.length ≤ 5*B+14 ∧ observationWork log ≤ 9844*(ctx.transcript.input.length+3403)+5*B := by
  intro log B safe
  by_cases valid : NativeGoldPcsBinding.check ctx.parameters ctx.query ctx.claimed = true
  · obtain ⟨n,k,matrices⟩ := (NativeGoldPcsBinding.check_iff ..).mp valid
    have geom := ClassicalGoldRoleBundle.stage_geometry b .finalInput
    have width : ctx.parameters.width.val ≤ 4 := role ▸ ClassicalGoldParameterBounds.stage_width _ _
    have h := width_four_price _ _ _ width (single_opening_count ctx single quiet fuel mem w safe)
    have v := calibrated_single_volume b .finalInput ctx role single quiet fuel mem w safe
    have q := CheckedPcsMetadataSize.query_length _ _ width matrices
    have values := CheckedPcsMetadataSize.row_length ctx.claimed
    rw [n,role,geom.1] at q
    rw [k,role,geom.2.1] at values
    change (NativeGoldPcsWire.queryCodec.encode ctx.query).length ≤ 9+324*9 at q
    change (NativeLookupRequestWire.rowCodec.encode ctx.claimed).length ≤ 9*(4+1) at values
    change observationWork log ≤ 9844*(ctx.transcript.input.length+
      ((NativeGoldPcsWire.queryCodec.encode ctx.query).length+(NativeLookupRequestWire.rowCodec.encode ctx.claimed).length)+433)+5*B at v
    exact ⟨h,by omega⟩
  · have empty : log = [] := invalid_single_log ctx single fuel mem w valid
    rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem after_price {M : Type} (ctx : Context) (b : Bundle) (role : ctx.input.parameters 0 = parameters b .finalInput)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table) (machine : NativeGoldSingleZeroVerifier.Machine)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) (w : World) :
    let log := (run (afterZero ctx tables machine single mem) w).run.2
    let B := (NativeGoldPcsOpening.codec.encode ctx.input.proof.extraction.opening).length
    ¬Slow log w → log.length ≤ 5*B+14 ∧ observationWork log ≤ 9844*(machine.inner.state.transcript.input.length+3403)+5*B := by
  dsimp only [afterZero]
  split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  rename_i terminal prepared
  have retained := (NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ prepared).2.2.2.2.1.trans role
  let call : NativeGoldRelationOpenings.Call := ⟨0,terminal.source,terminal.query,ctx.input.proof.extraction.value,ctx.input.proof.extraction.opening⟩
  let pc := call.context ctx.tables ctx.fieldFuel machine.inner.state.transcript
  let checked := (run (NativeGoldPcsProgram.program pc single ctx.workerFuel mem) w).run
  have charge := opening_cost pc b retained single quiet ctx.workerFuel mem w
  simp only [NativeGoldKeySwitchExtraction.openings,NativeGoldKeySwitchExtraction.items,NativeGoldRelationOpenings.loop,
    OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  change ¬Slow (checked.2++_) w → _
  cases NativeGoldRelationOpenings.advance ⟨machine.inner.state.transcript,mem,[]⟩ call checked.1 <;>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] <;> exact charge

/-- Final extraction charges the nine-variable ZeroCheck and its one coefficient
opening against their own proof fields, including all rejection paths. -/
theorem program_cost {M : Type} (ctx : Context) (b : Bundle) (role : ctx.input.parameters 0 = parameters b .finalInput)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) (w : World) :
    let log := (run (program ctx single mem) w).run.2
    let Z := (NativeGoldPackedZeroWire.instanceCodec.encode ctx.input.proof.extraction.zero).length
    let B := (NativeGoldPcsOpening.codec.encode ctx.input.proof.extraction.opening).length
    ¬Slow log w → log.length ≤ 5*B+3971 ∧ observationWork log ≤ 13801*(ctx.parent.input.length+45*(Z+296)+3403)+5*B := by
  intro log Z B safe
  cases tablesAt : NativeGoldKeySwitchTables.extraction ctx.input with
  | none =>
    have empty : log = [] := by simp only [log,program,tablesAt,run,CanonicalTranscriptSampler.run_pure]
    rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some tables =>
    let proof := ctx.input.proof.extraction.zero
    let alg := execute (shape ctx) proof ctx.zeroFuel (initial ctx.parent (shape ctx) proof) w
    let tail := (run (afterZero ctx tables alg.1 single mem) w).run.2
    have logs : log = alg.2++tail := by
      simp only [log,program,tablesAt,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldSingleZeroVerifier.run_steps]; rfl
    rw [logs] at safe ⊢
    have meter := zero_price ctx b role w
    have size : alg.1.inner.state.transcript.input.length ≤ ctx.parent.input.length+45*(Z+296) := meter.1
    have core := meter.2 (safe_of_subset safe (List.subset_append_left ..))
    have last := after_price ctx b role tables alg.1 single quiet mem w (safe_of_subset safe (List.subset_append_right ..))
    change alg.2.length ≤ 3957 ∧ observationWork alg.2 ≤ 3957*(ctx.parent.input.length+45*(Z+296)+166) at core
    change tail.length ≤ 5*B+14 ∧ observationWork tail ≤ 9844*(alg.1.inner.state.transcript.input.length+3403)+5*B at last
    rw [List.length_append,ConstructedGoldPbsExternalRadixCost.join]
    exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionCost
