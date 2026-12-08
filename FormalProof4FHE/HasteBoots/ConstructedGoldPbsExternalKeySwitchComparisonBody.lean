module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPrelude
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupBodyCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources)
open ConstructedGoldPbsExternalKeySwitchComparisonPrelude (begin_cost)
open ConstructedGoldPbsExternalKeySwitchComparisonPreparation (fork_cost prepare_cost)
open ConstructedGoldPbsExternalRadixCost (collector_scalar_budget terminal_bytes_bounded registered_body_cost)
open NativeSharedLookupParent (Oracle models)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Price the checked scalar packets and the child finish on the exact preparation
returned by registration. A successful body returns to the retained parent. -/
theorem body_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : Bundle) (roles : Sources b ctx.input)
    (one : ctx.input.config.repetitions.val = 1) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (r : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup r out)
    (f g t : ℕ) (prepared : NativeSharedLookupExecution.Preparation) :
    let l := NativeGoldRadixProgram.lookupContext ctx r
    (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests l.proof f g) w).run.1.1 = some prepared →
    let body := (run (NativeSharedLookupExecution.continueBody l.registry l.requests l.proof t prepared) w).run
    let key := 4608+1470*f+760*g+8192*t
    (body.2.length ≤ 3*t+4 ∧ observationWork body.2 ≤ 3*t*(key+2)+2*l.parent.input.length+2*key+82680) ∧
      ∀ result, body.1 = .bound result → result.parent.input.length = prepared.2.1.parent.input.length+116 ∧
        result.parent.input.length ≤ l.parent.input.length+39673 := by
  intro l success
  let row := NativeGoldBlockCode.description.row
  let pre := (run (NativeRegisteredLookup.prepare row l.registry l.helper l.parent l.requests) w).run
  obtain ⟨_,geom,_,selected⟩ := NativeRegisteredLookup.begin_metadata _ _ _ _ _ _ _ _ _ _ success
  simp only [NativeRegisteredLookup.begin,OracleProgram.run_bind,ObservationReplay.run_bind,selected,
    run,CanonicalTranscriptSampler.run_pure] at success
  obtain ⟨⟨state,ready⟩,started,rfl⟩ := Option.map_eq_some_iff.mp success
  obtain ⟨original,shape,_,compiled⟩ := NativeSharedLookupChild.launch_spec _ _ _ _ _ _ _ _ pre.1.1 w state ready started
  have chosen : pre.1.2.map Prod.fst = some geom := by rw [show pre.1.2 = _ from selected]; rfl
  have fork := fork_cost b ctx roles single batch mem w r out ran geom chosen shape
  have roots := fork.1
  rw [one,Nat.mul_one] at roots
  have parent := fork.2.2.2.2.1
  have child := fork.2.2.2.2.2
  rw [NativeSharedLookupChild.run_start] at parent child
  have scalar := collector_scalar_budget _ _ _ _ _ _ f g t _ w ready 13 4608 8192 (by decide) (by decide +kernel)
    (by decide) roots.le child compiled l.proof.algebra
  have numeric := NativeSharedLookupParent.preflight_numeric _ _ _ _ _ _ _
    (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ selected).2.2
  obtain ⟨first,head,_,width,_⟩ := NativeSharedLookupPreflight.registry_geometry _ _ _ _ numeric
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? (show first ∈ (l.registry.val.map Oracle.geometry).head? by rw [head]; rfl))
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have a := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  change s ∈ r.assembly.registry.val at member
  rw [a.2.2.2.1,a.2.1] at member
  have sourceWidth : s.parameters.width.val ≤ 4 := by
    rcases List.mem_append.mp member with digit | borrow
    · rw [roles.digit _ digit]; exact ClassicalGoldParameterBounds.stage_width _ _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
      change ctx.input.borrow.width.val ≤ 4
      rw [roles.borrow]; exact ClassicalGoldParameterBounds.stage_width _ _
  have slots := (prepare_cost b ctx roles single batch mem w r out ran).2.1
  have terminal := terminal_bytes_bounded _ _ _ _ shape 27 13 (by simp only [List.length_map]; exact slots.le)
    (shape.roots ▸ roots.le) (width ▸ sourceWidth)
  apply registered_body_cost l t _ 39557 1597 _ w _ scalar.2.2
  refine ⟨?_,?_,terminal⟩
  · change state.parent.input.length ≤ _; rw [original]; exact parent
  · change state.binding.label = _; rw [original]; rfl

theorem protocol_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) (f g t : ℕ) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let result := (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g t) w).run
    let ticks := 4*f+3*g
    let child := 4096+1470*f+760*g
    let key := 4608+1470*f+760*g+8192*t
    (result.2.length ≤ 90+ticks+3*t ∧ observationWork result.2 ≤
      6*l.parent.input.length+285578+ticks*child+3*t*(key+2)+2*key) ∧
      ∀ bound, result.1.1 = some (.bound bound) → bound.parent.input.length ≤ l.parent.input.length+39673 := by
  intro l result ticks child key
  let entry := (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
    l.requests l.proof f g) w).run
  have pre := begin_cost ctx b roles one single batch mem w reached out ran f g
  change entry.2.length ≤ 86+ticks ∧ observationWork entry.2 ≤ 4*l.parent.input.length+202898+ticks*child at pre
  dsimp only [result,NativeRegisteredLookup.protocol]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases selected : entry.1.1 with
  | none =>
    change _ = none at selected
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil,reduceCtorEq,IsEmpty.forall_iff]
    change (entry.2.length ≤ _ ∧ observationWork entry.2 ≤ _) ∧ _
    exact ⟨⟨by omega,by omega⟩,by simp⟩
  | some ready =>
    let body := (run (NativeSharedLookupExecution.continueBody l.registry l.requests l.proof t ready) w).run
    have tail := body_cost ctx b roles one single batch mem w reached out ran f g t ready selected
    change (body.2.length ≤ 3*t+4 ∧ observationWork body.2 ≤ 3*t*(key+2)+2*l.parent.input.length+2*key+82680) ∧ _ at tail
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    change ((entry.2++body.2).length ≤ _ ∧ observationWork (entry.2++body.2) ≤ _) ∧ _
    rw [List.length_append,ConstructedGoldPbsExternalRadixCost.join]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro bound success
    exact (tail.2 bound (Option.some.inj success)).2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody
