module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost
open NativeGoldMonomialPreparation (Context)
open NativeGoldMonomialProgram (Work)
open NativeGoldRelationOpenings (Item Result)
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeTranscript (Transcript)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalOpeningVolume (openingSize transcriptGrowth)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalMonomialPreparationCost (Inputs)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Both single PCS calls use the query returned by the product ZeroCheck.
Each response row and authentication proof is charged in its actual packet position. -/
theorem opening_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (single : NativeGoldPcsProgram.Scheduler M) (mem : M)
    (work : Work M) (out : Result M) (ran : (run (NativeGoldMonomialProgram.program ctx batch single mem) w).run.1 = .verification work out)
    (profile : (parameters b .coefficients).queries.val = 544)
    (quiet : ∀ p ws m w, (run (single p ws m) w).run.2 = []) :
    let B := (ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length +
      (ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let limit := work.ntt.parent.input.length+B+50649
    let log := (run (NativeGoldMonomialProgram.openings ctx work single) w).run.2
    let last := match out with | .done p | .stopped p _ _ => p.parent
    last.input.length ≤ limit ∧
      (¬Slow log w → log.length ≤ 5*B+28 ∧ observationWork log ≤ 19688*limit+5*B) := by
  intro B limit log last
  have origin := NativeGoldMonomialProgram.program_origin _ _ _ _ _ _ _ ran
  have ready := NativeGoldMonomialPreparation.program_origin _ _ _ origin.prepared
  have count := (NativeGoldMonomialWire.counts_spec _ _ ready.2.1).2.2.2.1
  have sizes := ClassicalGoldRoleBundle.stage_geometry b .coefficients
  have vars : ctx.evaluations.numVariables.val = 19 := i.evaluations ▸ sizes.1
  have width : ctx.evaluations.width.val = 4 := i.evaluations ▸ sizes.2.1
  have finished := origin.finished
  rw [origin.machine] at finished
  have parent := ConstructedGoldPbsExternalMonomialZeroCost.finished_growth ctx.evaluations vars width _ _ _ _ _ finished
  rw [←origin.machine] at parent
  have models := (NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ origin.terminal).2.2.2.2
  obtain ⟨geom,first,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid _ _ _ _ _ _ finished
  have dims := contract.dimensions work.claim List.mem_cons_self
  have shapeAt : geom.first = NativeGoldMonomialWire.productShape ctx.evaluations := Option.some.inj geom.head.symm
  let query := work.terminal.query
  have qsize := CheckedPcsMetadataSize.query_length query ctx.evaluations.width.val (by rw [width]) (fun pair h => by
    have present : NativeGoldPcsWire.pairModel pair ∈ work.terminal.query.models := List.mem_map_of_mem h
    rw [models,dims.1] at present
    exact valid _ present)
  have arity : query.val.length = 19 := calc
    _ = query.models.length := (List.length_map ..).symm
    _ = work.claim.query.length := congrArg List.length models
    _ = geom.first.numVariables.val := dims.2.1
    _ = _ := (congrArg (fun s : NativeGoldPackedShape.Shape => s.numVariables.val) shapeAt).trans vars
  rw [arity] at qsize
  let items := NativeGoldMonomialProgram.items ctx work
  have two : items.length ≤ 2 := by simp only [items,NativeGoldMonomialProgram.items,List.length_zip,count]; omega
  have roles (item : Item) (member : item ∈ items) : item.1.1.parameters = parameters b .coefficients := by
    have hit := (List.of_mem_zip (List.of_mem_zip member).1).1
    rw [ready.2.2.2.1] at hit
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
    rw [←eq]; exact i.evaluations
  have packet := ConstructedGoldPbsExternalOpeningVolume.wire_sum work.start.evaluations.val ctx.proof.values.val ctx.proof.openings.val
  change (items.map (fun item => (NativeLookupRequestWire.rowCodec.encode item.1.2).length+openingSize item)).sum ≤ B at packet
  have less (ls : List Item) : (ls.map openingSize).sum ≤
      (ls.map (fun item => (NativeLookupRequestWire.rowCodec.encode item.1.2).length+openingSize item)).sum := by
    induction ls with
    | nil => rfl
    | cons i ls ih => exact Nat.add_le_add (Nat.le_add_left _ _) ih
  have bytes := (less items).trans packet
  have quotas := ConstructedGoldPbsExternalOpeningVolume.growth_sum query items 544 (fun item h =>
    (congrArg (fun p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => p.queries.val) (roles item h)).trans profile)
  have copies := Nat.mul_le_mul_right ((NativeGoldPcsWire.queryCodec.encode query).length+8*544+700) two
  have growth : work.machine.inner.state.transcript.input.length+(items.map (transcriptGrowth query)).sum ≤ limit := by
    rw [quotas]
    change _ ≤ work.ntt.parent.input.length+B+50649
    omega
  let before : NativeGoldRelationOpenings.Progress M := ⟨work.machine.inner.state.transcript,work.ntt.memory,[]⟩
  have moved := ConstructedGoldPbsExternalNttParent.loop_growth ctx.tables query ctx.fieldFuel single ctx.workerFuel 0 items before w
  change (match (run (NativeGoldMonomialProgram.openings ctx work single) w).run.1 with
    | .done p | .stopped p _ _ => p.parent).input.length ≤ _ at moved
  rw [origin.opened] at moved
  refine ⟨moved.trans growth,?_⟩
  intro safe
  have h := ConstructedGoldPbsExternalOpeningCost.relation_opening_count ctx.tables query ctx.fieldFuel single quiet ctx.workerFuel
    0 items before w (fun item hit => by rw [roles item hit]; exact sizes.2.1.le) safe
  have v := ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume b ctx.tables query ctx.fieldFuel single quiet ctx.workerFuel
    0 items before w (fun item hit => ⟨.coefficients,roles item hit⟩) safe
  change log.length ≤ 5*(items.map openingSize).sum+14*items.length at h
  change observationWork log ≤ items.length*(9844*(work.machine.inner.state.transcript.input.length+_))+5*_ at v
  have vol := Nat.mul_le_mul two (Nat.mul_le_mul_left 9844 growth)
  exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialOpeningCost
