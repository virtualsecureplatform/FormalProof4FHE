module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchBindingCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsValidationCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldKeySwitchInput (Context Bound Work)
open NativeGoldNttRelationSampling (Compression)
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs input_role context_small)
open ConstructedGoldPbsExternalOpeningVolume (transcriptGrowth openingSize claimSize)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRadixCost (join)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def openingBytes (ctx : Context) := (NativeGoldPcsOpening.codec.encode ctx.input.proof.inputOpening).length

private theorem binding_cost (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World) :
    let log := (run (NativeGoldKeySwitchInput.binding ctx) w).run.2
    log.length ≤ 1 ∧ observationWork log ≤ 513 := by
  suffices fit : ConstructedGoldPbsValidationCost.Fits (NativeGoldKeySwitchInput.binding ctx) 1 from fit w
  unfold NativeGoldKeySwitchInput.binding
  apply ConstructedGoldPbsValidationCost.bind_fits (n := 0)
    (ConstructedGoldPbsValidationCost.context_fits _ (context_small b ctx.input i 3))
  intro key
  cases key <;> exact ConstructedGoldPbsValidationCost.pure_fits _ _

private theorem binding_growth (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (bound : Bound) (w : World)
    (table : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (boundAt : (run (NativeGoldKeySwitchInput.binding ctx) w).run.1 = some bound) :
    bound.parent.input.length ≤ ctx.parent.input.length+18621 := by
  have formed := NativeGoldKeySwitchTables.input_spec _ _ table
  have size : ctx.table.values.length ≤ 2048 := by
    rw [formed.2.1,List.length_append,List.length_map,List.length_take,i.polynomial]; omega
  obtain ⟨_,parent,words⟩ := NativeGoldKeySwitchInputFrames.binding_attachment ctx w bound boundAt size
  have row := CheckedPcsMetadataSize.row_length bound.words
  rw [parent]
  simp only [NativeGoldKeySwitchReceiptSequence.bindingFrame,NativeTranscript.absorb,List.length_append,
    TranscriptFrame.encode_length,List.length_ofFn]
  have : (NativeTranscript.utf8 "canonical key-switch known input v1").length = 35 := by decide +kernel
  rw [words] at row
  omega

private theorem sampled_query (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World)
    (bound : Bound) (sampled : Compression) (work : Work)
    (done : (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.1 = .done sampled)
    (prepared : NativeGoldKeySwitchInput.prepare ctx bound sampled = some work) :
    (NativeGoldPcsWire.queryCodec.encode work.query).length ≤ 2925 := by
  let pp := ctx.input.parameters 3
  have role := input_role b _ i
  have geometry := ClassicalGoldRoleBundle.stage_geometry b .finalInput
  have four : pp.width.val = 4 := by dsimp only [pp]; rw [role]; exact geometry.2.1
  have nine : pp.numVariables.val = 9 := by dsimp only [pp]; rw [role]; exact geometry.1
  have trace := NativeGoldKeySwitchSampling.compress_trace pp.width ctx.fieldFuel pp.numVariables.val ⟨bound.parent,[]⟩ w
  have entries := trace.completed sampled done
  have requests := trace.requests sampled done
  have models := (NativeGoldKeySwitchInput.prepare_spec _ _ _ _ prepared).2.2.1
  have size : work.query.val.length = 9 := calc
    _ = work.query.models.length := (List.length_map ..).symm
    _ = sampled.entries.length := by rw [models]; exact List.length_map ..
    _ = 9 := by simpa only [List.length_nil,Nat.zero_add,nine] using entries.1
  have price := CheckedPcsMetadataSize.query_length work.query 4 (by decide) (by
    intro pair hit
    have present : NativeGoldPcsWire.pairModel pair ∈ work.query.models := List.mem_map_of_mem hit
    rw [models] at present
    obtain ⟨entry,member,eq⟩ := List.mem_map.mp present
    have checked := (entries.2 entry member).resolve_left (List.not_mem_nil (a := entry))
    have asked := (requests entry member).resolve_left (List.not_mem_nil (a := entry))
    have amount := NativePrimeRequest.finished_length _ _ _ _ _ _ _ _ _ checked.1
    have words : entry.1.values.length = 4 := by rw [NativeGoldNttRelationSampling.Draw.values,List.length_map,amount,asked.2,four]
    have valid := NativeGoldAccumulatorDuplicateMiss.pair_valid _ _ words checked.2
    rw [eq] at valid
    exact valid)
  simpa only [size] using price

private theorem opening_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World)
    (bound : Bound) (sampled : Compression) (work : Work)
    (done : (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.1 = .done sampled)
    (prepared : NativeGoldKeySwitchInput.prepare ctx bound sampled = some work)
    (table : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (profile : (parameters b .finalInput).queries.val = 544)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) :
    let result := (run (NativeGoldKeySwitchInput.openings ctx work single mem) w).run
    let limit := sampled.parent.input.length+openingBytes ctx+8022
    (∀ final, result.1 = .done final → final.parent.input.length ≤ limit) ∧
      (¬Slow result.2 w → result.2.length ≤ 5*openingBytes ctx+14 ∧ observationWork result.2 ≤ 9844*limit+5*openingBytes ctx) := by
  intro result limit
  let items := NativeGoldKeySwitchInput.items ctx work
  let before : NativeGoldRelationOpenings.Progress M := ⟨work.sampled.parent,mem,[]⟩
  have role := input_role b _ i
  have four : (ctx.input.parameters 3).width.val = 4 := role ▸ (ClassicalGoldRoleBundle.stage_geometry b .finalInput).2.1
  have q := sampled_query ctx b i w bound sampled work done prepared
  have shape := NativeGoldKeySwitchTables.input_spec _ _ table
  have origin := NativeGoldKeySwitchInput.prepare_spec _ _ _ _ prepared
  have value := NativeGoldPackedFold.evaluate_length _ _ _ origin.2.2.2
  have row := CheckedPcsMetadataSize.row_length work.value
  rw [value,shape.2.2.2.1,four] at row
  have quotas : (ctx.input.parameters 3).queries.val = 544 := role ▸ profile
  have grow : before.parent.input.length+(items.map (transcriptGrowth work.query)).sum ≤ limit := by
    simp only [before,items,NativeGoldKeySwitchInput.items,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,transcriptGrowth,claimSize,openingSize,origin.2.1,quotas,limit,openingBytes]
    omega
  have roles (item : NativeGoldRelationOpenings.Item) (member : item ∈ items) : item.1.1.parameters = parameters b .finalInput := by
    obtain rfl := List.mem_singleton.mp member
    exact role
  have moved := ConstructedGoldPbsExternalNttParent.loop_growth ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0 items before w
  refine ⟨?_,?_⟩
  · intro final ok
    change (match result.1 with | .done p | .stopped p _ _ => p.parent).input.length ≤ _ at moved
    rw [ok] at moved
    exact moved.trans grow
  · intro safe
    have h := ConstructedGoldPbsExternalOpeningCost.relation_opening_count ctx.tables work.query ctx.fieldFuel single quiet ctx.workerFuel 0 items before w
      (fun item member => by rw [roles item member]; exact (ClassicalGoldRoleBundle.stage_geometry b .finalInput).2.1.le) safe
    have v := ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume b ctx.tables work.query ctx.fieldFuel single quiet ctx.workerFuel 0 items before w
      (fun item member => ⟨.finalInput,roles item member⟩) safe
    simpa only [result,NativeGoldKeySwitchInput.openings,before,items,NativeGoldKeySwitchInput.items,List.length_singleton,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.one_mul,Nat.mul_one,openingSize,openingBytes] using And.intro h (v.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left items.length (Nat.mul_le_mul_left 9844 grow)) _))

/-- Nine 4-word lane requests add exactly 2,844 transcript bytes on completion.
Partial sampling is charged through the last attempted draw. -/
theorem sampling_cost (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (bound : Bound) (w : World) :
    let result := (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run
    (∀ sampled, result.1 = .done sampled → sampled.parent.input.length = bound.parent.input.length+2844) ∧
      (¬Slow result.2 w → result.2.length ≤ 144 ∧ observationWork result.2 ≤ 9*(16*(bound.parent.input.length+3020)+310)) := by
  let pp := ctx.input.parameters 3
  let label := NativeTranscript.utf8 "canonical key-switch public input challenges"
  have length : label.length = 44 := by decide +kernel
  have role := input_role b _ i
  have four : pp.width.val = 4 := by dsimp only [pp]; rw [role]; exact (ClassicalGoldRoleBundle.stage_geometry b .finalInput).2.1
  have nine : pp.numVariables.val = 9 := by dsimp only [pp]; rw [role]; exact (ClassicalGoldRoleBundle.stage_geometry b .finalInput).1
  have price := ConstructedGoldPbsExternalAccumulatorCost.lane_sampling_cost pp.width ctx.fieldFuel label
    (NativeGoldKeySwitchSampling.compress pp.width ctx.fieldFuel) (fun _ => rfl) (fun _ _ => rfl)
    pp.numVariables.val ⟨bound.parent,[]⟩ w four (bound.parent.input.length+2844) (by rw [length,nine])
  change (∀ sampled, (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.1 = .done sampled → sampled.parent.input.length =
      bound.parent.input.length+(228+2*label.length)*pp.numVariables.val) ∧
    (¬Slow (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.2 w → (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.2.length ≤
      pp.numVariables.val*16 ∧ observationWork (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run.2 ≤
      pp.numVariables.val*(16*(bound.parent.input.length+2844+(132+label.length))+310)) at price
  rw [length,nine,Nat.add_assoc bound.parent.input.length] at price
  exact price

/-- All exits of the public negative-mask input check, including a malformed opening or an
interrupted field draw, on the actual table reconstructed from the final accumulator. -/
theorem input_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx.input) (w : World)
    (table : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (profile : (parameters b .finalInput).queries.val = 544)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M) :
    let full := (run (NativeGoldKeySwitchInput.program ctx single mem) w).run
    let B := openingBytes ctx
    let cap := ctx.parent.input.length+B+29487
    (∀ work final, full.1 = .verification work (.done final) → final.parent.input.length ≤ cap) ∧
      (¬Slow full.2 w → full.2.length ≤ 5*B+159 ∧ observationWork full.2 ≤ 10000*cap+5*B) := by
  intro full B cap
  let bindRun := (run (NativeGoldKeySwitchInput.binding ctx) w).run
  have front := binding_cost ctx b i w
  change bindRun.2.length ≤ 1 ∧ observationWork bindRun.2 ≤ 513 at front
  dsimp only [full,NativeGoldKeySwitchInput.program]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases got : bindRun.1 with
  | none =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine ⟨fun _ _ eq => by contradiction,fun _ => ?_⟩
    change bindRun.2.length ≤ _ ∧ observationWork bindRun.2 ≤ _
    dsimp only [cap]; exact ⟨by omega,by omega⟩
  | some bound =>
    let draw := (run (NativeGoldKeySwitchInput.sampling ctx bound) w).run
    let tail := (run (NativeGoldKeySwitchInput.afterSampling ctx bound single mem draw.1) w).run
    have bindSize := binding_growth ctx b i bound w table got
    have draws := sampling_cost ctx b i bound w
    change (∀ sampled, draw.1 = .done sampled → sampled.parent.input.length = _) ∧
      (¬Slow draw.2 w → draw.2.length ≤ 144 ∧ observationWork draw.2 ≤ _) at draws
    have tailPrice :
        (∀ work final, tail.1 = .verification work (.done final) → final.parent.input.length ≤ cap) ∧
        (¬Slow tail.2 w → tail.2.length ≤ 5*B+14 ∧ observationWork tail.2 ≤ 9844*cap+5*B) := by
      cases sampledAt : draw.1 with
      | suspended _ _ _ _ | invalid _ _ =>
        dsimp only [tail]; rw [sampledAt]
        exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
      | done sampled =>
        have size := draws.1 sampled sampledAt
        have le : sampled.parent.input.length+B+8022 ≤ cap := by dsimp only [cap]; omega
        dsimp only [tail]; rw [sampledAt]
        simp only [NativeGoldKeySwitchInput.afterSampling]
        cases formed : NativeGoldKeySwitchInput.prepare ctx bound sampled with
        | none => exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
        | some work =>
          simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
          have paid := opening_cost ctx b i w bound sampled work sampledAt formed table profile single quiet mem
          constructor
          · intro actual final eq
            exact (paid.1 final (NativeGoldKeySwitchInput.Outcome.verification.inj eq).2).trans le
          · intro safe
            obtain ⟨h,v⟩ := paid.2 safe
            exact ⟨h,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 le) _)⟩
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    refine ⟨tailPrice.1,?_⟩
    change ¬Slow (bindRun.2++(draw.2++tail.2)) w → _
    intro safe
    have rest := safe_of_subset safe (List.subset_append_right ..)
    obtain ⟨h,v⟩ := draws.2 (safe_of_subset rest (List.subset_append_left ..))
    obtain ⟨hh,vv⟩ := tailPrice.2 (safe_of_subset rest (List.subset_append_right ..))
    change (bindRun.2++(draw.2++tail.2)).length ≤ _ ∧ observationWork (bindRun.2++(draw.2++tail.2)) ≤ _
    simp only [List.length_append,join]
    dsimp only [cap] at *
    exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputCost
