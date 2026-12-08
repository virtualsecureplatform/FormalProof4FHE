module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldMonomialPreparation (Context Start)
open NativeGoldNttRelationWire (coefficientVariables rowVariables)
open NativeGoldPbsNttLoop (Item)
open NativeGoldPbsParameters (contextInput context_exact)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Inputs (b : Bundle) (ctx : Context) : Prop where
  evaluations : ctx.evaluations = parameters b .coefficients
  coefficients : ∀ s ∈ ctx.coefficients.val, s.parameters = parameters b .coefficients
  polynomial : ctx.plan.n.val = 1024
  rotations : ctx.plan.rotations.length = 728

/-- Recover the public plan and both original coefficient roles at the actual accumulator handoff. -/
theorem handoff_inputs {M : Type} (ctx : ConstructedGoldClassicalMonomialEntry.Context M)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalMonomialEntry.Prefix M) (native : Context)
    (ran : (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.accumulator mem) w).run.1 = prior.outcome)
    (made : ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior = some native) :
    Inputs ctx.accumulator.radix.ntt.bundle native := by
  let ntt := ctx.accumulator.radix.ntt
  let before := prior.prior
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ made
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.accumulator mem w prior.prior prior.shape prior.ntt prior.radix prior.built _ ran
  have radix := ConstructedGoldClassicalRadixEntry.program_origin _ _ _ _ _ _ _ acc.1
  have orig := ConstructedGoldClassicalNttEntry.program_origin _ _ _ _ _ _ radix.1
  have facts := ConstructedGoldClassicalPbsEntry.initialized ntt.bundle ntt.id ntt.lutStep ntt.repetitions ntt.binary ntt.switching
    ntt.statement ntt.proof ntt.runtime ntt.single mem w before.profile before.parent before.inputs before.binding before.keys
    before.built before.prepared before.machine before.claim before.query before.terminal before.progress orig.1
  have plan := NativeGoldPublicPlanBounds.build _ _ _ facts.2.2.2.1
  have shapes := ConstructedGoldPbsExternalAccumulatorCost.built_inputs ctx.accumulator prior.prior prior.built prior.radix acc.2.1
  obtain ⟨_,_,_,_,_,_,sources⟩ := (ConstructedGoldClassicalAccumulatorEntry.build_spec _ _ _ acc.2.1).2.1
  refine ⟨allocation.2.2.2.1,?_,?_,?_⟩
  · intro s h
    rw [allocation.2.2.2.2.1] at h
    apply shapes.roles s
    change s ∈ prior.built.sources.val
    rw [sources]
    exact List.mem_append_left _ (List.mem_of_mem_take h)
  · rw [allocation.2.2.1]; exact congrArg Fin.val plan.1
  · rw [allocation.2.2.1]; exact plan.2

/-- The two source contexts and evaluation context cost at most three hash observations,
including when any guard stops preparation early. -/
theorem preparation_cost (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World) :
    let res := (run (NativeGoldMonomialPreparation.program ctx) w).run
    res.2.length ≤ 3 ∧ observationWork res.2 ≤ 1539 := by
  have sources := ConstructedGoldPbsExternalHadamardCost.context_cost ctx.coefficients.val w
    (fun s h => i.coefficients s h ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .coefficients)
  have evalSize : (contextInput ctx.evaluations).length ≤ 512 := i.evaluations ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .coefficients
  dsimp only at sources ⊢
  have tail : (run (NativeGoldMonomialPreparation.program ctx) w).run.2 =
      (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) w).run.2 := by
    simp only [NativeGoldMonomialPreparation.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    cases (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) w).run.1 <;>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  change (run (NativeGoldMonomialPreparation.program ctx) w).run.2.length ≤ _ ∧
    observationWork (run (NativeGoldMonomialPreparation.program ctx) w).run.2 ≤ _
  rw [tail]
  unfold NativeGoldMonomialWire.binding
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · rename_i two
    simp only [not_not] at two
    cases NativeGoldMonomialWire.variableCount ctx.plan ctx.evaluations.width with
    | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some vars =>
      dsimp only
      split
      · cases NativeGoldMonomialWire.table ctx.tables ctx.plan.n with
        | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
        | some root =>
          simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
          cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.coefficients.val) w).run.1 with
          | none => simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨by omega,by omega⟩
          | some keys =>
            dsimp only
            split
            · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,context_exact]
              cases NativeGoldMonomialWire.planBytes ctx.plan <;>
                simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.length_append,List.length_singleton,
                  ConstructedGoldPbsExternalRadixCost.join]
              all_goals
                change _ ≤ 3 ∧ _ + (1 + (contextInput ctx.evaluations).length) ≤ 1539
                exact ⟨by omega,by omega⟩
            · simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨by omega,by omega⟩
      · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

/-- Both monomial header frames together grow the original parent by at most 7176 bytes. -/
theorem prepared_growth (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World) (start : Start)
    (ready : (run (NativeGoldMonomialPreparation.program ctx) w).run.1 = .prepared start) :
    start.parent.input.length ≤ ctx.parent.input.length+7176 := by
  have orig := NativeGoldMonomialPreparation.program_origin _ _ _ ready
  have hdr := NativeGoldMonomialWire.binding_origin _ _ _ _ _ _ _ orig.1
  have valid := hdr.2.1
  simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row _ _ _ hdr.2.2.2.1
  have keys := NativeGoldLinearFrameSize.keys_length start.bound.keys
  have plan := NativeGoldMonomialTranscriptExtension.plan_bytes_length _ _ hdr.2.2.2.2.2.1
  have root := NativeUsizeMessage.encode_length (NativeGoldSolinas.raw start.bound.root)
  have two := (NativeGoldMonomialWire.counts_spec _ _ orig.2.1).1
  have roots := NativeGoldSetupFrameSize.roots_length ctx.proof.evaluations
  have l1 : (NativeTranscript.utf8 "packed canonical backend expected monomial product v1").length = 53 := by decide +kernel
  have l2 : (NativeTranscript.utf8 "public canonical monomial NTT roots").length = 35 := by decide +kernel
  rw [orig.2.2.2.2,hdr.2.2.2.2.2.2]
  simp only [NativeGoldMonomialWire.bindRoots,NativeGoldMonomialWire.append,NativeTranscript.appendBytes,NativeTranscript.absorb,
    List.length_append,TranscriptFrame.encode_length,List.length_ofFn,NativeFieldWire.gold]
  change ((NativePrefixCodec.vector NativeByteCodec.digest).encode ctx.proof.evaluations).length ≤ _ at roots
  rw [i.rotations] at plan
  omega

/-- A rejection in either of the two monomial NTT children is covered by the
encoded monomial NTT proof bytes. A successful pair also has a bounded parent. -/
theorem ntt_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World)
    (start : Start) (ready : (run (NativeGoldMonomialPreparation.program ctx) w).run.1 = .prepared start)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (profile : (parameters b .coefficients).queries.val = 544)
    (quiet : ∀ p ws m w, (run (batch p ws m) w).run.2 = []) :
    let B := (ctx.proof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
    let limit := ctx.parent.input.length+B+133004
    let result := (run (NativeGoldMonomialPreparation.nttProgram ctx start batch mem) w).run
    ¬Slow result.2 w → result.2.length ≤ 5*B+432 ∧ observationWork result.2 ≤ 40000*(limit+90000)+5*B ∧
      ∀ final, result.1 = .done final → final.parent.input.length ≤ limit := by
  intro B limit result safe
  have orig := NativeGoldMonomialPreparation.program_origin _ _ _ ready
  have count := (NativeGoldMonomialWire.counts_spec _ _ orig.2.1).2.1
  have fields := NativeGoldNttRelationWire.construct_spec _ _ _ _ orig.2.2.1
  have geo := ClassicalGoldRoleBundle.stage_geometry b .coefficients
  have v : ctx.evaluations.numVariables.val = 19 := i.evaluations ▸ geo.1
  have width : ctx.evaluations.width.val = 4 := i.evaluations ▸ geo.2.1
  have n : start.shape.polynomialSize.val = 1024 := (congrArg Fin.val fields.1).trans i.polynomial
  have four : start.shape.width.val = 4 := (congrArg Fin.val fields.2.1).trans width
  have polys : start.shape.numPolynomials.val = 2048 := fields.2.2.1.trans (by rw [i.polynomial,v,width]; decide +kernel)
  have rows : rowVariables start.shape = 11 := by rw [rowVariables,polys]; decide +kernel
  have vars : coefficientVariables start.shape = 8 := by rw [coefficientVariables,n,four]; decide +kernel
  let items := NativeGoldMonomialPreparation.items ctx start
  have two : items.length ≤ 2 := by simp only [items,NativeGoldMonomialPreparation.items,List.length_zip,count]; omega
  have bytes : (items.map ConstructedGoldPbsExternalNttLoopCost.size).sum ≤ B :=
    ConstructedGoldPbsExternalNttLoopCost.item_sum _ _
  have roles (item : Item) (member : item ∈ items) : ConstructedGoldPbsExternalNttLoopCost.Sources b item := by
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    refine ⟨i.coefficients _ pair.1,?_⟩
    have ev := pair.2
    rw [orig.2.2.2.1] at ev
    obtain ⟨_,_,atSource⟩ := List.mem_map.mp ev
    rw [←atSource]
    exact i.evaluations
  have growth := prepared_growth ctx b i w start ready
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables start.shape ctx.fieldFuel batch ctx.workerFuel 0 items ⟨start.parent,mem,[]⟩ w
  have bounds := ConstructedGoldPbsExternalNttLoopCost.trace_budget trace b profile four rows vars quiet roles limit (by
    change start.parent.input.length+_+_ ≤ ctx.parent.input.length+B+133004; omega) safe
  change result.2.length ≤ _ ∧ observationWork result.2 ≤ _ ∧ _ at bounds
  have price := Nat.mul_le_mul_right (20000*(limit+90000)) two
  exact ⟨by omega,by omega,bounds.2.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialPreparationCost
