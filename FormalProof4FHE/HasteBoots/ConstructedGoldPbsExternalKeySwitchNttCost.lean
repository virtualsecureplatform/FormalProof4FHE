module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost
open NativeGoldKeySwitchPrefix (Context Prepared nttProgram)
open ConstructedGoldPbsExternalKeySwitchGate (Gate program afterInput afterBinding gate_cost)
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs)
open ConstructedGoldPbsExternalNttLoopCost (RoleSources role_trace_budget)
open NativeGoldPbsNttLoop (Item)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open OracleProgram (run)
open InputIndexedOracle (World)
noncomputable section

theorem ready_links {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M)
    (mem : M) (w : World) (prep : Prepared M) (ready : (run (program ctx single mem) w).run.1 = .ready prep) :
    (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) w).run.1 = some prep.keys ∧
    NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prep.shape := by
  have linked (bound table) (result : NativeGoldKeySwitchInput.Outcome M)
      (ok : (run (afterInput ctx bound table result) w).run.1 = .ready prep) :
      (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) w).run.1 = some prep.keys ∧
    NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prep.shape := by
    unfold afterInput at ok
    split at ok
    · rename_i work progress
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at ok
      cases eq : (run (NativeGoldKeySwitchPrefix.links ctx bound table work progress) w).run.1 with
      | none => rw [eq] at ok; cases ok
      | some p =>
        rw [eq] at ok; cases ok
        exact (NativeGoldKeySwitchPrefix.links_origin _ _ _ _ _ _ _ eq).2.2.2.2
    · cases ok
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at ready
  cases eq : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) w).run.1 with
  | none => rw [eq] at ready; cases ready
  | some bound =>
    simp only [eq,afterBinding] at ready
    split at ready
    · cases atTable : NativeGoldKeySwitchTables.input ctx.input with
      | none => rw [atTable] at ready; cases ready
      | some t =>
        rw [atTable] at ready
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at ready
        exact linked _ _ _ ready
    · cases ready

theorem ready_shape {M : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler M)
    (mem : M) (w : World) (prep : Prepared M) (ready : (run (program ctx single mem) w).run.1 = .ready prep) :
    NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prep.shape :=
  (ready_links ctx single mem w prep ready).2

/-- All fourteen final-key transforms share the key-switch input opening's returned
parent and scheduler memory. A failure in an intermediate child is covered as well. -/
theorem transforms_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (quietSingle : ∀ p ws m v, (run (single p ws m) v).run.2 = [])
    (quietBatch : ∀ p ws m v, (run (batch p ws m) v).run.2 = []) (mem : M) (w : World)
    (profile : (parameters b .finalInput).queries.val = 544)
    (prep : Prepared M) (ready : (run (program ctx single mem) w).run.1 = .ready prep) :
    let B := (ctx.input.proof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
    let limit := prep.input.parent.input.length+B+880796
    let result := (run (nttProgram ctx prep batch) w).run
    ¬Slow result.2 w → result.2.length ≤ 5*B+3024 ∧ observationWork result.2 ≤ 280000*(limit+90000)+5*B ∧
      ∀ final, result.1 = .done final → final.parent.input.length ≤ limit := by
  intro B limit result safe
  have dims := NativeGoldNttRelationWire.construct_spec _ _ _ _ (ready_shape _ _ _ _ _ ready)
  have role : ctx.input.parameters 0 = parameters b .finalInput := i.roles 0
  have geo := ClassicalGoldRoleBundle.stage_geometry b .finalInput
  have arity : (ctx.input.parameters 0).numVariables.val = 9 := role ▸ geo.1
  have width : (ctx.input.parameters 0).width.val = 4 := role ▸ geo.2.1
  have four : prep.shape.width.val = 4 := dims.2.1 ▸ width
  have polynomial : prep.shape.polynomialSize.val = 1024 := dims.1 ▸ i.polynomial
  have count := dims.2.2.1
  rw [arity,width,i.polynomial] at count
  have rows : NativeGoldNttRelationWire.rowVariables prep.shape ≤ 11 := by
    rw [NativeGoldNttRelationWire.rowVariables,count]; decide
  have vars : NativeGoldNttRelationWire.coefficientVariables prep.shape = 8 := by
    rw [NativeGoldNttRelationWire.coefficientVariables,polynomial,four]; decide
  have booked := (gate_cost ctx b i w single quietSingle mem profile).1 prep ready
  let items := NativeGoldKeySwitchWire.nttItems ctx.input
  have n : items.length ≤ 14 := by
    simp only [items,NativeGoldKeySwitchWire.nttItems,List.length_zip,booked.2.2,Nat.min_le_right]
  have bytes : (items.map ConstructedGoldPbsExternalNttLoopCost.size).sum ≤ B :=
    ConstructedGoldPbsExternalNttLoopCost.item_sum _ _
  have roles (item : Item) (member : item ∈ items) : RoleSources b .finalInput item := by
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    obtain ⟨_,_,co⟩ := List.mem_map.mp pair.1
    obtain ⟨_,_,ev⟩ := List.mem_map.mp pair.2
    constructor
    · rw [←co]; exact i.roles 0
    · rw [←ev]; exact i.roles 1
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables prep.shape ctx.fieldFuel batch ctx.workerFuel 0 items
    ⟨prep.input.parent,prep.input.memory,[]⟩ w
  have bounded : (parameters b .finalInput).width.val ≤ 4 ∧ (parameters b .finalInput).numVariables.val ≤ 19 :=
    ⟨geo.2.1.le,(show (parameters b .finalInput).numVariables.val = 9 from geo.1).le.trans (by decide)⟩
  have budget := role_trace_budget trace b .finalInput bounded profile four rows vars quietBatch roles limit (by
    change prep.input.parent.input.length+_+_ ≤ prep.input.parent.input.length+B+880796; omega) safe
  change result.2.length ≤ _ ∧ observationWork result.2 ≤ _ ∧ _ at budget
  have cap := Nat.mul_le_mul_right (20000*(limit+90000)) n
  exact ⟨by omega,by omega,budget.2.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost
