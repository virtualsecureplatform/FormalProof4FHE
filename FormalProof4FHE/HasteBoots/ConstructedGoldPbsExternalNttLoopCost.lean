module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
open NativeGoldPbsNttLoop (Call Item Progress Trace Result)
open NativeGoldNttRelationWire (Shape rowVariables coefficientVariables)
open NativeTranscript (Observation)
open ConstructedGoldPbsExternalNttChildCost (child_cost child_growth proofBytes)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ClassicalGoldRoleBundle (Bundle parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def size (i : Item) := proofBytes i.2
def RoleSources (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (i : Item) := i.1.1.parameters = parameters bundle stage ∧
  i.1.2.parameters = parameters bundle stage

theorem role_trace_budget {M : Type} {tables : NativeGoldBlockCode.Tables} {shape : Shape}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler M} {fuel : ℕ} {w : World} {ix : ℕ}
    {items : List Item} {before : Progress M} {result : Result M} {log : List Observation}
    (trace : Trace tables shape fieldFuel choose fuel w ix items before result log)
    (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (geometry : (parameters bundle stage).width.val ≤ 4 ∧ (parameters bundle stage).numVariables.val ≤ 19)
    (profile : (parameters bundle stage).queries.val = 544)
    (width : shape.width.val = 4) (rows : rowVariables shape ≤ 11) (vars : coefficientVariables shape = 8)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (roles : ∀ i ∈ items, RoleSources bundle stage i)
    (limit : ℕ) (room : before.parent.input.length+(items.map size).sum+items.length*62914 ≤ limit) (safe : ¬Slow log w) :
    log.length ≤ 5*(items.map size).sum+216*items.length ∧
    observationWork log ≤ items.length*(20000*(limit+90000))+5*(items.map size).sum ∧
    ∀ final, result = .done final → final.parent.input.length ≤ limit := by
  let K := 20000*(limit+90000)
  change _ ∧ observationWork log ≤ items.length*K+5*(items.map size).sum ∧ _
  have head (index : ℕ) (item : Item) (old : Progress M) (out : NativeGoldNttRelationProgram.Outcome M) (ls : List Observation)
      (ran : (run (NativeGoldNttRelationProgram.program ((⟨index,item.1.1,item.1.2,item.2⟩ : Call).context
        tables shape fieldFuel fuel old.parent) choose old.memory) w).run = (out,ls))
      (source : RoleSources bundle stage item) (bounded : ¬Slow ls w) (space : old.parent.input.length+size item ≤ limit) :
      ls.length ≤ 5*size item+216 ∧ observationWork ls ≤ K+5*size item := by
    let ctx := (⟨index,item.1.1,item.1.2,item.2⟩ : Call).context tables shape fieldFuel fuel old.parent
    have cost := ConstructedGoldPbsExternalNttChildCost.role_child_cost ctx bundle stage geometry choose quiet old.memory w source.1 source.2 width rows vars profile
    dsimp only at cost
    rw [ran] at cost
    exact ⟨(cost bounded).1,(cost bounded).2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 20000 (Nat.add_le_add_right space 90000)) _)⟩
  induction trace with
  | done =>
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    intro final same
    cases same
    simpa only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using room
  | stopped index item rest old out ls ran _ =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rest.length] at room ⊢
    obtain ⟨h,v⟩ := head index item old out ls ran (roles item List.mem_cons_self) safe (by omega)
    exact ⟨by omega,ConstructedGoldPbsExternalNttChildCost.stop_volume _ _ v,fun _ impossible => by contradiction⟩
  | passed index item rest old after out ls result tail ran advanced _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rest.length] at room ⊢
    have source := roles item List.mem_cons_self
    have one := safe_of_subset safe (List.subset_append_left ..)
    obtain ⟨h,v⟩ := head index item old out ls ran source one (by omega)
    obtain ⟨work,final,returned,moved⟩ := NativeGoldPbsNttLoop.advance_spec _ _ _ _ advanced
    let ctx := (⟨index,item.1.1,item.1.2,item.2⟩ : Call).context tables shape fieldFuel fuel old.parent
    have ok : ¬Slow (run (NativeGoldNttRelationProgram.program ctx choose old.memory) w).run.2 w := by rw [ran]; exact one
    have growth := ConstructedGoldPbsExternalNttChildCost.role_child_growth ctx bundle stage geometry choose quiet old.memory w source.1 source.2 width vars profile work final
      ((congrArg Prod.fst ran).trans returned) ok
    have nextSize : after.parent.input.length ≤ old.parent.input.length+size item+62914 := by rw [moved]; exact growth
    obtain ⟨hh,vv,done⟩ := ih (fun i mem => roles i (List.mem_cons_of_mem _ mem)) (by omega) (safe_of_subset safe (List.subset_append_right ..))
    rw [List.length_append,ConstructedGoldPbsExternalNttChildCost.work_append]
    exact ⟨by omega,ConstructedGoldPbsExternalNttChildCost.pass_volume v vv,done⟩

private abbrev Sources (bundle : Bundle) := RoleSources bundle .coefficients

private theorem trace_budget {M : Type} {tables : NativeGoldBlockCode.Tables} {shape : Shape}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler M} {fuel : ℕ} {w : World} {ix : ℕ}
    {items : List Item} {before : Progress M} {result : Result M} {log : List Observation}
    (trace : Trace tables shape fieldFuel choose fuel w ix items before result log)
    (bundle : Bundle) (profile : (parameters bundle .coefficients).queries.val = 544)
    (width : shape.width.val = 4) (rows : rowVariables shape = 11) (vars : coefficientVariables shape = 8)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (roles : ∀ i ∈ items, Sources bundle i)
    (limit : ℕ) (room : before.parent.input.length+(items.map size).sum+items.length*62914 ≤ limit) (safe : ¬Slow log w) :
    log.length ≤ 5*(items.map size).sum+216*items.length ∧
    observationWork log ≤ items.length*(20000*(limit+90000))+5*(items.map size).sum ∧
    ∀ final, result = .done final → final.parent.input.length ≤ limit := by
  have geo := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  exact role_trace_budget trace bundle .coefficients ⟨geo.2.1.le,geo.1.le⟩ profile width rows.le vars quiet roles limit room safe

private theorem item_sum (sources : List (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored ×
    NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (xs : List NativeGoldNttRelationWire.Proof) :
    ((sources.zip xs).map size).sum ≤ (xs.flatMap NativeGoldNttRelationWire.proofCodec.encode).length := by
  induction sources generalizing xs with
  | nil => exact Nat.zero_le _
  | cons s rest ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
      exact Nat.add_le_add_left (ih xs) _

open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)

/-- The sequential transform stage of the calibrated byte verifier, including
a stop in any of its seventeen children. -/
theorem handoff_loop_cost {M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof M)
    (roots : Roots) (p : Packet Unit) (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : Shape) (result : Result M)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching).inner =
      publicSetup roots) (id : ctx.id = roots.id) (statement : ctx.statement = p.statement) (payload : ctx.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx mem) w).run.1 = .verification prior shape result)
    (profile : (parameters ctx.bundle .coefficients).queries.val = 544)
    (quiet : ∀ p ws m w, (run (ctx.batch p ws m) w).run.2 = []) :
    let b := (requestCodec.encode p).length
    let log := (run (ConstructedGoldClassicalNttEntry.tailProgram ctx prior shape) w).run.2
    ¬Slow log w → log.length ≤ 5*b+3672 ∧ observationWork log ≤ 340000*(3*b+1569753)+5*b ∧
      ∀ final, result = .done final → final.parent.input.length ≤ 3*b+1479753 := by
  intro b log safe
  have orig := ConstructedGoldClassicalNttEntry.program_origin _ _ _ _ _ _ entered
  have reached : ConstructedGoldClassicalNttEntry.handoff (run (ConstructedGoldClassicalNttEntry.prefixProgram ctx mem) w).run.1 = some prior := by
    rw [orig.1]; rfl
  have parent := ConstructedGoldPbsExternalNttParent.handoff_parent ctx roots p mem w prior setup id statement payload reached
  dsimp only at parent
  rw [profile,Nat.add_assoc (2*_)] at parent
  change prior.progress.parent.input.length ≤ 2*b+410215 at parent
  have geo := ConstructedGoldClassicalNttEntry.initialized_shape _ _ _ _ _ _ entered
  have counts := ConstructedGoldClassicalNttEntry.prefix_counts _ _ _ _ orig.1
  let items := ConstructedGoldClassicalNttEntry.items ctx
  have n : items.length = 17 := by simp only [items,ConstructedGoldClassicalNttEntry.items,NativeGoldPbsParameters.publicSources,
    List.length_zip,List.length_map,counts.1,counts.2.1,counts.2.2,Nat.min_self]
  have roles (item : Item) (member : item ∈ items) : Sources ctx.bundle item := by
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    obtain ⟨_,_,co⟩ := List.mem_map.mp pair.1
    obtain ⟨_,_,ev⟩ := List.mem_map.mp pair.2
    constructor
    · rw [←co]; rfl
    · rw [←ev]; rfl
  have bytes : (items.map size).sum ≤ b := by
    apply (item_sum _ _).trans
    rw [payload]
    simp only [b,requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
      NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
    omega
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0 items
    ⟨prior.progress.parent,prior.progress.memory,[]⟩ w
  have bounds := trace_budget trace ctx.bundle profile geo.2.1 geo.2.2.2.1 geo.2.2.2.2 quiet roles (3*b+1479753) (by
    rw [n]; change prior.progress.parent.input.length+_+17*62914 ≤ _; omega) safe
  change log.length ≤ _ ∧ observationWork log ≤ _ ∧
    (∀ final, (run (ConstructedGoldClassicalNttEntry.tailProgram ctx prior shape) w).run.1 = .done final → _) at bounds
  rw [orig.2.2,n] at bounds
  exact ⟨by omega,by omega,bounds.2.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
