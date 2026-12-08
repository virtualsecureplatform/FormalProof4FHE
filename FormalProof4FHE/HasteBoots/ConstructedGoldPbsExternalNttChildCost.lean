module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost
open NativeGoldNttRelationOpenings (Call Item Progress Trace Result)
open NativeGoldNttRelationProgram (Context)
open NativeTranscript (Observation)
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldNttRelationSampling (Prepared)
open ConstructedGoldPbsExternalOpeningVolume (ntt_batch_cost ntt_batch_growth)
open ConstructedGoldPbsExternalNttSamplingCost (foldedBytes sampling_cost_le prepared_growth)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ClassicalGoldRoleBundle (Bundle parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem work_append (a b : List Observation) : observationWork (a++b) = observationWork a+observationWork b := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]; omega

private def size (i : Item) := (NativeGoldBatchOpening.codec.encode i.2).length

private theorem stop_volume {v k x : ℕ} (n y : ℕ) (h : v ≤ k+5*x) :
    v ≤ n*k+k+5*(x+y) := by omega

private theorem pass_volume {v w n k x y : ℕ} (h : v ≤ k+5*x) (t : w ≤ n*k+5*y) :
    v+w ≤ n*k+k+5*(x+y) := by omega

/-- Each reached batch pays for its own serialized opening. The second
batch may also hash the transcript returned by the first one. -/
private theorem opening_trace {M : Type} {tables : NativeGoldBlockCode.Tables} {qs : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler M} {fuel : ℕ} {w : World} {ix : ℕ}
    {items : List Item} {before : Progress M} {result : Result M} {log : List Observation}
    (trace : Trace tables qs fieldFuel choose fuel w ix items before result log)
    (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (boundedRole : (parameters bundle stage).width.val ≤ 4 ∧ (parameters bundle stage).numVariables.val ≤ 19)
    (profile : (parameters bundle stage).queries.val = 544)
    (count : qs.val.length ≤ 4) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = [])
    (roles : ∀ i ∈ items, i.1.1.parameters = parameters bundle stage)
    (limit : ℕ) (room : before.parent.input.length+(items.map size).sum+items.length*29930 ≤ limit) (safe : ¬Slow log w) :
    log.length ≤ 5*(items.map size).sum+14*items.length ∧
    observationWork log ≤ items.length*(9844*(limit+25291))+5*(items.map size).sum ∧
    ∀ final, result = .done final → final.parent.input.length ≤ limit := by
  have head (index : ℕ) (item : Item) (old : Progress M) (out : NativeGoldBatchPcsProgram.Outcome M) (ls : List Observation)
      (call : (run (NativeGoldBatchPcsProgram.program ((⟨index,item.1.1,qs,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent)
        choose fuel old.memory) w).run = (out,ls))
      (role : item.1.1.parameters = parameters bundle stage) (bounded : ¬Slow ls w) :
      ls.length ≤ 5*size item+14 ∧ observationWork ls ≤ 9844*(old.parent.input.length+25291)+5*size item := by
    let ctx := (⟨index,item.1.1,qs,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent
    have price := ntt_batch_cost bundle stage ctx role (by change item.1.1.parameters.width.val ≤ 4; rw [role]; exact boundedRole.1)
      (by change item.1.1.parameters.numVariables.val ≤ 19; rw [role]; exact boundedRole.2) count choose quiet fuel old.memory w
    dsimp only at price
    rw [call] at price
    exact price bounded
  let K := 9844*(limit+25291)
  change _ ∧ observationWork log ≤ items.length*K+5*(items.map size).sum ∧ _
  have cap (p unitBytes volume : ℕ) (under : p ≤ limit) (cost : volume ≤ 9844*(p+25291)+5*unitBytes) :
      volume ≤ K+5*unitBytes :=
    cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 (Nat.add_le_add_right under 25291)) _)
  induction trace with
  | done =>
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    intro final same
    cases same
    simpa only [List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,Nat.add_zero] using room
  | stopped index item rest old out ls ran _ =>
    obtain ⟨h,v⟩ := head index item old out ls ran (roles item List.mem_cons_self) safe
    have price := cap _ _ _ (by exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans room)) v
    clear v
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rest.length] at room ⊢
    exact ⟨by omega,stop_volume _ _ price,fun _ impossible => by contradiction⟩
  | passed index item rest old after out ls result tail ran advanced _ ih =>
    have role := roles item List.mem_cons_self
    obtain ⟨h,v⟩ := head index item old out ls ran role (safe_of_subset safe (List.subset_append_left ..))
    obtain ⟨work,completion,next,returned,accepted,moved⟩ := NativeGoldNttRelationOpenings.advance_spec _ _ _ _ advanced
    let ctx := (⟨index,item.1.1,qs,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent
    have growth := ntt_batch_growth ctx (by change item.1.1.parameters.width.val ≤ 4; rw [role]; exact boundedRole.1)
      (by change item.1.1.parameters.numVariables.val ≤ 19; rw [role]; exact boundedRole.2) count choose fuel old.memory w work completion
      ((congrArg Prod.fst ran).trans returned) next accepted
    change next.input.length ≤ old.parent.input.length+size item+8*item.1.1.parameters.queries.val+25578 at growth
    rw [role,profile,Nat.add_assoc (old.parent.input.length+size item)] at growth
    have nextSize : after.parent.input.length ≤ old.parent.input.length+size item+29930 := by rw [moved]; dsimp only; omega
    have price := cap _ _ _ (by exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans room)) v
    clear v
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rest.length] at room ⊢
    obtain ⟨hh,vv,done⟩ := ih (fun i mem => roles i (List.mem_cons_of_mem _ mem)) (by omega) (safe_of_subset safe (List.subset_append_right ..))
    rw [List.length_append,work_append]
    exact ⟨by omega,pass_volume price vv,done⟩

def proofBytes (proof : Proof) := (NativeGoldNttRelationWire.proofCodec.encode proof).length

private theorem opening_bytes (ctx : Context) (work : Prepared) :
    foldedBytes ctx.proof+((NativeGoldNttRelationProgram.items ctx work).map size).sum = proofBytes ctx.proof := by
  simp only [NativeGoldNttRelationProgram.items,size,foldedBytes,proofBytes,NativeGoldNttRelationWire.proofCodec,
    NativeGoldNttRelationWire.proofEquiv,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,
    List.length_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem prepared_openings {M : Type} (ctx : Context) (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (boundedRole : (parameters bundle stage).width.val ≤ 4 ∧ (parameters bundle stage).numVariables.val ≤ 19) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (w : World)
    (co : ctx.coefficients.parameters = parameters bundle stage)
    (ev : ctx.evaluations.parameters = parameters bundle stage)
    (width : ctx.shape.width.val = 4) (vars : NativeGoldNttRelationWire.coefficientVariables ctx.shape = 8)
    (profile : (parameters bundle stage).queries.val = 544) (work : Prepared)
    (sampled : (run (NativeGoldNttRelationProgram.sampling ctx) w).run.1 = .prepared work) :
    let runOpen := (run (NativeGoldNttRelationProgram.openings ctx work choose mem) w).run
    let P := ctx.parent.input.length
    let B := proofBytes ctx.proof
    ¬Slow runOpen.2 w → runOpen.2.length ≤ 5*B+28 ∧
      observationWork runOpen.2 ≤ 2*(9844*(P+B+88205))+5*B ∧
      ∀ final, runOpen.1 = .done final → final.parent.input.length ≤ P+B+62914 := by
  intro runOpen P B safe
  have origin := NativeGoldNttRelationSampling.program_origin _ _ _ _ _ _ _ _ _ sampled
  have points := NativeGoldNttRelationData.rowPoints_spec _ _ _ origin.2.2.2.1
  have query := (NativeGoldNttRelationData.prepare_spec _ _ _ _ _ origin.2.2.2.2.2.2).1.length_eq
  have count : work.obligations.queries.val.length ≤ 4 := (query.symm.trans (points.2.2.trans width)).le
  have roles (i : Item) (atItem : i ∈ NativeGoldNttRelationProgram.items ctx work) :
      i.1.1.parameters = parameters bundle stage := by
    simp only [NativeGoldNttRelationProgram.items,List.mem_cons,List.not_mem_nil,or_false] at atItem
    rcases atItem with rfl | rfl
    · exact co
    · exact ev
  have t := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,mem,[]⟩ w
  have start := prepared_growth ctx work w sampled vars
  have booked := opening_bytes ctx work
  have n : (NativeGoldNttRelationProgram.items ctx work).length = 2 := rfl
  have bounds := opening_trace t bundle stage boundedRole profile count quiet roles (P+B+62914) (by
    rw [n]; change work.compression.parent.input.length+_+2*29930 ≤ ctx.parent.input.length+proofBytes ctx.proof+62914
    omega) safe
  change runOpen.2.length ≤ _ ∧ observationWork runOpen.2 ≤ _ ∧ _ at bounds
  rw [n] at bounds
  change foldedBytes ctx.proof+_ = B at booked
  exact ⟨by omega,by omega,bounds.2.2⟩

/-- Entire row-tensor child with both ordered PCS openings, including early
returns and partial worker execution. B is the canonical size of this child. -/
theorem role_child_cost {M : Type} (ctx : Context) (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (boundedRole : (parameters bundle stage).width.val ≤ 4 ∧ (parameters bundle stage).numVariables.val ≤ 19) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (w : World)
    (co : ctx.coefficients.parameters = parameters bundle stage)
    (ev : ctx.evaluations.parameters = parameters bundle stage)
    (width : ctx.shape.width.val = 4) (rows : NativeGoldNttRelationWire.rowVariables ctx.shape ≤ 11)
    (vars : NativeGoldNttRelationWire.coefficientVariables ctx.shape = 8)
    (profile : (parameters bundle stage).queries.val = 544) :
    let P := ctx.parent.input.length
    let B := proofBytes ctx.proof
    let log := (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*B+216 ∧ observationWork log ≤ 20000*(P+B+90000)+5*B := by
  intro P B
  have source := ConstructedGoldPbsSetupInputLengths.context_bytes bundle stage
  have sampler := sampling_cost_le ctx w width rows vars (co ▸ source) (ev ▸ source)
  have tables : foldedBytes ctx.proof ≤ B := by
    simp only [B,proofBytes,foldedBytes,NativeGoldNttRelationWire.proofCodec,NativeGoldNttRelationWire.proofEquiv,
      NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]
    omega
  dsimp only
  simp only [NativeGoldNttRelationProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases sampled : (run (NativeGoldNttRelationProgram.sampling ctx) w).run.1 <;>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  all_goals intro safe
  all_goals try exact ⟨(sampler safe).1.trans (by omega),(sampler safe).2.trans (by dsimp only [P]; omega)⟩
  rename_i work
  obtain ⟨h,v⟩ := sampler (safe_of_subset safe (List.subset_append_left ..))
  obtain ⟨hh,vv,_⟩ := prepared_openings ctx bundle stage boundedRole choose quiet mem w co ev width vars profile work sampled
    (safe_of_subset safe (List.subset_append_right ..))
  rw [List.length_append,work_append]
  dsimp only [P,B] at *
  exact ⟨by omega,by omega⟩

theorem role_child_growth {M : Type} (ctx : Context) (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (boundedRole : (parameters bundle stage).width.val ≤ 4 ∧ (parameters bundle stage).numVariables.val ≤ 19) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (w : World)
    (co : ctx.coefficients.parameters = parameters bundle stage)
    (ev : ctx.evaluations.parameters = parameters bundle stage)
    (width : ctx.shape.width.val = 4) (vars : NativeGoldNttRelationWire.coefficientVariables ctx.shape = 8)
    (profile : (parameters bundle stage).queries.val = 544) (work : Prepared) (final : Progress M)
    (completed : (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.1 = .verification work (.done final))
    (safe : ¬Slow (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.2 w) :
    final.parent.input.length ≤ ctx.parent.input.length+proofBytes ctx.proof+62914 := by
  have facts := NativeGoldNttRelationProgram.program_origin ctx choose mem w work (.done final) completed
  rw [facts.log] at safe
  exact (prepared_openings ctx bundle stage boundedRole choose quiet mem w co ev width vars profile work facts.sampled
    (safe_of_subset safe (List.subset_append_right ..))).2.2 final facts.opened


theorem child_cost {M : Type} (ctx : Context) (bundle : Bundle) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (w : World)
    (co : ctx.coefficients.parameters = parameters bundle .coefficients)
    (ev : ctx.evaluations.parameters = parameters bundle .coefficients)
    (width : ctx.shape.width.val = 4) (rows : NativeGoldNttRelationWire.rowVariables ctx.shape = 11)
    (vars : NativeGoldNttRelationWire.coefficientVariables ctx.shape = 8)
    (profile : (parameters bundle .coefficients).queries.val = 544) :
    let P := ctx.parent.input.length
    let B := proofBytes ctx.proof
    let log := (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*B+216 ∧ observationWork log ≤ 20000*(P+B+90000)+5*B := by
  have geom := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  have bounded : (parameters bundle .coefficients).width.val ≤ 4 ∧ (parameters bundle .coefficients).numVariables.val ≤ 19 :=
    ⟨geom.2.1.le,geom.1.le⟩
  exact role_child_cost ctx bundle .coefficients bounded choose quiet mem w co ev width rows.le vars profile

theorem child_growth {M : Type} (ctx : Context) (bundle : Bundle) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (w : World)
    (co : ctx.coefficients.parameters = parameters bundle .coefficients)
    (ev : ctx.evaluations.parameters = parameters bundle .coefficients)
    (width : ctx.shape.width.val = 4) (vars : NativeGoldNttRelationWire.coefficientVariables ctx.shape = 8)
    (profile : (parameters bundle .coefficients).queries.val = 544) (work : Prepared) (final : Progress M)
    (completed : (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.1 = .verification work (.done final))
    (safe : ¬Slow (run (NativeGoldNttRelationProgram.program ctx choose mem) w).run.2 w) :
    final.parent.input.length ≤ ctx.parent.input.length+proofBytes ctx.proof+62914 := by
  have geom := ClassicalGoldRoleBundle.stage_geometry bundle .coefficients
  have bounded : (parameters bundle .coefficients).width.val ≤ 4 ∧ (parameters bundle .coefficients).numVariables.val ≤ 19 :=
    ⟨geom.2.1.le,geom.1.le⟩
  exact role_child_growth ctx bundle .coefficients bounded choose quiet mem w co ev width vars profile work final completed safe

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttChildCost
