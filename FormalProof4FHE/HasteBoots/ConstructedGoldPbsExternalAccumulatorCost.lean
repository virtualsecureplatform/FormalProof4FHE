module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchGrowth
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldAccumulatorProgram (Context)
open NativeTranscript (Transcript Observation)
open NativeGoldNttRelationSampling (Compression sample)
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalOpeningVolume (prime_finished_size prime_volume)
open ConstructedGoldPbsExternalRadixCost (join)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

set_option maxRecDepth 4096

structure Inputs (b : Bundle) (ctx : Context) : Prop where
  roles : ∀ s ∈ ctx.sources.val, s.parameters = parameters b .coefficients
  polynomial : ctx.shape.polynomialSize.val = 1024
  rows : NativeGoldAccumulatorWire.rowVariables ctx.shape = 10

/-- The original four accumulator roots, coefficient root and two input roots all use
the calibrated coefficient-role parameters. -/
theorem built_inputs {M : Type} (ctx : ConstructedGoldClassicalAccumulatorEntry.Context M)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (before : NativeGoldPbsRadixLoop.Progress M) (ok : ConstructedGoldClassicalAccumulatorEntry.build ctx prior = some built) :
    Inputs ctx.radix.ntt.bundle (ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx built before) := by
  have order := ConstructedGoldClassicalAccumulatorEntry.build_parameters ctx prior built ok
  have shape := (ConstructedGoldClassicalAccumulatorEntry.build_spec ctx prior built ok).2.2.1
  have fields := NativeGoldAccumulatorWire.construct_spec _ _ _ shape
  have padded : built.shape.paddedRounds.val = 1024 := fields.2.2.1.trans (by change 2^(NativeGoldBlockCode.nextLog 728) = 1024; decide +kernel)
  refine ⟨?_,congrArg Fin.val fields.1,?_⟩
  · intro s member
    change s ∈ built.sources.val at member
    have listed := List.mem_map_of_mem (f := NativeSharedLookupParent.Oracle.parameters) member
    rw [order] at listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with h|h|h|h|h|h|h <;> exact h
  · change built.shape.paddedRounds.val.log2 = 10
    rw [padded]; decide

abbrev bindingRun (ctx : Context) (w : World) :=
  (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) w).run

/-- Seven context hashes cover every binding outcome, including shape and source rejection. -/
theorem binding_cost (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World) :
    (bindingRun ctx w).2.length ≤ 7 ∧ observationWork (bindingRun ctx w).2 ≤ 3591 := by
  have price := ConstructedGoldPbsExternalHadamardCost.context_cost ctx.sources.val w
    (fun s h => i.roles s h ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .coefficients)
  dsimp only [bindingRun]
  unfold NativeGoldAccumulatorWire.binding
  cases ctx.sources.val.head? with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some first =>
    dsimp only
    split
    · rename_i valid
      simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
      dsimp only at price
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) w).run.1 with
      | none => simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨by omega,by omega⟩
      | some keys => dsimp only; split <;> simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] <;> exact ⟨by omega,by omega⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem binding_growth (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World) (bound : NativeGoldAccumulatorWire.Bound)
    (ok : (bindingRun ctx w).1 = some bound) :
    bound.first.parameters = parameters b .coefficients ∧ bound.parent.input.length ≤ ctx.parent.input.length+37870 := by
  have origin := NativeGoldAccumulatorWire.binding_origin _ _ _ _ _ w bound ok
  have valid := origin.2.1
  simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val w bound.keys.val origin.2.2.1
  have size := NativeGoldAccumulatorTranscriptExtension.payload_length ctx.shape ctx.initial ctx.final bound.keys
  have n := i.polynomial
  refine ⟨i.roles _ (List.mem_of_mem_head? origin.1),?_⟩
  rw [origin.2.2.2]
  simp only [NativeGoldAccumulatorWire.append,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
  have label : (NativeTranscript.utf8 "packed accumulator canonical linkage v1").length = 39 := by decide +kernel
  omega

open NativeGoldNttRelationSampling (Result Request step)
open OracleProgram (Program bind)

/-- Work of sequential four-word lane requests, parameterized by the actual challenge label
and the two defining equations of the native sampler. -/
theorem lane_sampling_cost (width : NativeUsizeMessage.Usize) (fuel : ℕ) (label : InputIndexedOracle.Input)
    (compress : ℕ → Compression → Program Result) (zero : ∀ old, compress 0 old = .pure (.done old))
    (next : ∀ n old, compress (n+1) old = bind (sample fuel ⟨old.parent,label,width⟩) (fun status =>
      match step old ⟨old.parent,label,width⟩ status with
      | .suspended s => .pure (.suspended old ⟨old.parent,label,width⟩ s n)
      | .invalid draw => .pure (.invalid old draw)
      | .next after => compress n after))
    (count : ℕ) (before : Compression) (w : World) (four : width.val = 4) (limit : ℕ)
    (room : before.parent.input.length+(228+2*label.length)*count ≤ limit) :
    let result := (run (compress count before) w).run
    (∀ final, result.1 = .done final → final.parent.input.length = before.parent.input.length+(228+2*label.length)*count) ∧
    (¬Slow result.2 w → result.2.length ≤ count*16 ∧ observationWork result.2 ≤ count*(16*(limit+(132+label.length))+310)) := by
  let K := 16*(limit+(132+label.length))+310
  induction count generalizing before with
  | zero =>
    rw [zero]
    exact ⟨fun _ eq => by cases eq; simp,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | succ n ih =>
    rw [next,OracleProgram.run_bind,ObservationReplay.run_bind]
    let req : Request := ⟨before.parent,label,width⟩
    let draw := (run (sample fuel req) w).run
    rw [Nat.mul_succ] at room
    have one (safe : ¬Slow draw.2 w) : draw.2.length ≤ 16 ∧ observationWork draw.2 ≤ K := by
      have h := ConstructedGoldPbsExternalOpeningCost.field_count (NativePrimeRequest.prepare before.parent .vector) label width.val fuel w safe
      have v := prime_volume before.parent label width fuel w safe
      change draw.2.length ≤ attempts width.val+3 at h
      change observationWork draw.2 ≤ (attempts width.val+3)*(before.parent.input.length+132+label.length)+2*(35+8*(attempts width.val+2)) at v
      rw [four] at h v
      rw [Nat.add_assoc] at v
      exact ⟨h,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (by omega : before.parent.input.length ≤ limit) _)) _)⟩
    cases advanced : step before req draw.1 with
    | suspended st | invalid st =>
      dsimp only
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      refine ⟨fun _ eq => by contradiction,?_⟩
      intro safe
      obtain ⟨h,v⟩ := one safe
      change draw.2.length ≤ (n+1)*16 ∧ observationWork draw.2 ≤ (n+1)*K
      rw [Nat.succ_mul,Nat.succ_mul]
      exact ⟨by omega,v.trans (Nat.le_add_left ..)⟩
    | next middle =>
      obtain ⟨state,parent,_,done,_,moved⟩ := NativeGoldNttRelationSampling.step_spec _ _ _ _ advanced
      have frame := prime_finished_size before.parent label width fuel w state parent done
      have grew : middle.parent.input.length = before.parent.input.length+(228+2*label.length) := by rw [moved]; dsimp only; omega
      have tail := ih middle (by omega)
      let ls := (run (compress n middle) w).run
      change (∀ final, ls.1 = .done final → _) ∧ (¬Slow (draw.2++ls.2) w → _ ∧ _)
      rw [Nat.mul_succ]
      refine ⟨fun final eq => by have last := tail.1 final eq; omega,?_⟩
      intro safe
      obtain ⟨h,v⟩ := one (safe_of_subset safe (List.subset_append_left ..))
      obtain ⟨hh,vv⟩ := tail.2 (safe_of_subset safe (List.subset_append_right ..))
      change ls.2.length ≤ n*16 at hh
      change observationWork ls.2 ≤ n*K at vv
      change (draw.2++ls.2).length ≤ (n+1)*16 ∧ observationWork (draw.2++ls.2) ≤ (n+1)*K
      rw [List.length_append,join,Nat.succ_mul,Nat.succ_mul]
      exact ⟨by omega,(Nat.add_le_add v vv).trans_eq (Nat.add_comm ..)⟩

/-- Every completed accumulator lane challenge adds 306 bytes. The work bound includes a stop during sampling. -/
theorem sampling_cost (width : NativeUsizeMessage.Usize) (fuel count : ℕ) (before : Compression)
    (w : World) (four : width.val = 4) (limit : ℕ) (room : before.parent.input.length+306*count ≤ limit) :
    let result := (run (NativeGoldAccumulatorSampling.compress width fuel count before) w).run
    (∀ final, result.1 = .done final → final.parent.input.length = before.parent.input.length+306*count) ∧
    (¬Slow result.2 w → result.2.length ≤ count*16 ∧ observationWork result.2 ≤ count*(16*(limit+171)+310)) := by
  let label := NativeTranscript.utf8 "accumulator independent lane challenges"
  have length : label.length = 39 := by decide +kernel
  simpa only [length] using lane_sampling_cost width fuel label (NativeGoldAccumulatorSampling.compress width fuel)
    (fun _ => rfl) (fun _ _ => rfl) count before w four limit (by simpa only [length] using room)

open NativeGoldNttRelationOpenings (Call Progress)
private def encodedOpening (c : Call) := (NativeGoldBatchOpening.codec.encode c.opening).length

private theorem zip_bytes {A : Type} (xs : List A) (os : List NativeGoldBatchOpening.Opening) :
    ((xs.zip os).map (fun p => (NativeGoldBatchOpening.codec.encode p.2).length)).sum ≤
      (os.flatMap NativeGoldBatchOpening.codec.encode).length := by
  induction xs generalizing os with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases os with
    | nil => exact Nat.zero_le _
    | cons o os =>
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
      exact Nat.add_le_add_left (ih os) _

/-- The seven source families have 13, 1, 3, 2, 1, 1 and 1 queries. All calls draw from
the corresponding ordered opening field. -/
private theorem call_inputs (ctx : Context) (b : Bundle) (i : Inputs b ctx) (q : NativeGoldAccumulatorProgram.Queries)
    (raw : NativeGoldAccumulatorQueries.families ctx.shape q.bound.first.parameters.width q.compression.pairs = some q.raw)
    (packed : NativeGoldAccumulatorQueries.packed q.raw = some q.packed) :
    let calls := NativeGoldAccumulatorProgram.calls ctx q
    calls.length ≤ 7 ∧ (calls.map encodedOpening).sum ≤ (ctx.proof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length ∧
      ∀ c ∈ calls, c.source.parameters = parameters b .coefficients ∧ c.query.val.length ≤ 13 := by
  intro calls
  have order := NativeGoldAccumulatorQueries.families_counts _ _ _ _ raw
  rw [i.rows] at order
  have families := NativeGoldAccumulatorQueries.packed_spec _ _ packed
  have seven : q.packed.val.length = 7 := families.length_eq.symm.trans (by simpa only [List.length_map,List.length_cons,List.length_nil] using congrArg List.length order)
  let xs := (ctx.sources.val.zip q.packed.val).zip ctx.proof.values.val
  have os := zip_bytes xs ctx.proof.openings.val
  have size : (calls.map encodedOpening).sum ≤ (ctx.proof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length := by
    change (((xs.zip ctx.proof.openings.val).zipIdx.map _).map encodedOpening).sum ≤ _
    simp only [List.map_map]
    rw [show ((xs.zip ctx.proof.openings.val).zipIdx.map (encodedOpening ∘ _)) =
      (((xs.zip ctx.proof.openings.val).zipIdx.map Prod.fst).map (fun p => (NativeGoldBatchOpening.codec.encode p.2).length)) by rw [List.map_map]; rfl]
    rw [List.zipIdx_map_fst]
    exact os
  refine ⟨?_,size,?_⟩
  · simp only [calls,NativeGoldAccumulatorProgram.calls,List.length_map,List.length_zipIdx,List.length_zip,seven]; omega
  · intro c mem
    obtain ⟨entry,member,rfl⟩ := List.mem_map.mp mem
    have pair := List.mem_map_of_mem (f := Prod.fst) member
    rw [List.zipIdx_map_fst] at pair
    have origin := List.of_mem_zip (List.of_mem_zip (List.of_mem_zip pair).1).1
    obtain ⟨family,found,related⟩ := NativeGoldPackedZeroDimensions.related_right families _ origin.2
    have count := List.mem_map_of_mem (f := List.length) found
    rw [order] at count
    simp only [List.mem_cons,List.not_mem_nil,or_false] at count
    exact ⟨i.roles _ origin.1,related.length_eq ▸ (by omega)⟩

def lastProgress {M : Type} : NativeGoldNttRelationOpenings.Result M → Progress M
  | .done p | .stopped p _ _ => p

private theorem opening_loop_cost {M : Type} {tables : NativeGoldBlockCode.Tables} {fieldFuel workerFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {w : World} {calls : List Call} {before : Progress M} {result log}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel w calls before result log)
    (b : Bundle) (quota : (parameters b .coefficients).queries.val = 544)
    (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (inputs : ∀ c ∈ calls, c.source.parameters = parameters b .coefficients ∧ c.query.val.length ≤ 13)
    (cap : ℕ) (room : before.parent.input.length+(calls.map encodedOpening).sum+85820*calls.length ≤ cap) :
    (lastProgress result).parent.input.length ≤ cap ∧ (¬Slow log w → log.length ≤ 5*(calls.map encodedOpening).sum+14*calls.length ∧
      observationWork log ≤ calls.length*(9844*(cap+81181))+5*(calls.map encodedOpening).sum) := by
  have geometry := ClassicalGoldRoleBundle.stage_geometry b .coefficients
  have head (c : Call) (parent : Transcript) (mem : M) (out ls)
      (ran : (run (NativeGoldBatchPcsProgram.program (c.context tables fieldFuel parent) choose workerFuel mem) w).run = (out,ls))
      (role : c.source.parameters = parameters b .coefficients) (count : c.query.val.length ≤ 13)
      (fits : parent.input.length ≤ cap) (safe : ¬Slow ls w) :
      ls.length ≤ 5*encodedOpening c+14 ∧ observationWork ls ≤ 9844*(cap+81181)+5*encodedOpening c := by
    have cost := ConstructedGoldPbsExternalOpeningVolume.batch_cost_for_queries b .coefficients (c.context tables fieldFuel parent) role
      (show c.source.parameters.width.val ≤ 4 from role ▸ geometry.2.1.le) (show c.source.parameters.numVariables.val ≤ 19 from role ▸ geometry.1.le) 13 count choose quiet workerFuel mem w
    rw [ran] at cost
    obtain ⟨n,v⟩ := cost safe
    exact ⟨n,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right fits _)) _)⟩
  induction trace with
  | done old => exact ⟨by change old.parent.input.length ≤ cap; omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | stopped c cs old out ls ran halted =>
    refine ⟨by change old.parent.input.length ≤ cap; omega,?_⟩
    intro safe
    obtain ⟨role,small⟩ := inputs c List.mem_cons_self
    obtain ⟨n,v⟩ := head c old.parent old.memory out ls ran role small (by omega) safe
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul cs.length]
    exact ⟨by omega,v.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_left 5 (Nat.le_add_right ..)))⟩
  | passed c cs old after out ls result later ran advanced tail ih =>
    obtain ⟨role,small⟩ := inputs c List.mem_cons_self
    obtain ⟨work,completion,parent,same,accepted,moved⟩ := NativeGoldNttRelationOpenings.advance_spec _ _ _ _ advanced
    have grew := ConstructedGoldPbsExternalOpeningVolume.batch_growth_for_queries (c.context tables fieldFuel old.parent)
      (show c.source.parameters.width.val ≤ 4 from role ▸ geometry.2.1.le) (show c.source.parameters.numVariables.val ≤ 19 from role ▸ geometry.1.le) 13 small choose workerFuel old.memory w work completion
      ((congrArg Prod.fst ran).trans same) parent accepted
    change parent.input.length ≤ old.parent.input.length+encodedOpening c+8*c.source.parameters.queries.val+81468 at grew
    rw [role,quota] at grew
    have fits : old.parent.input.length ≤ cap := by omega
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ 85820 cs.length] at room
    obtain ⟨last,price⟩ := ih (fun c h => inputs c (List.mem_cons_of_mem _ h)) (by rw [moved]; dsimp only; omega)
    refine ⟨last,?_⟩
    intro safe
    obtain ⟨h,u⟩ := head c old.parent old.memory out ls ran role small fits (safe_of_subset safe (List.subset_append_left ..))
    obtain ⟨n,v⟩ := price (safe_of_subset safe (List.subset_append_right ..))
    simp only [List.length_append,join,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul cs.length]
    exact ⟨by omega,by omega⟩

open NativeGoldAccumulatorProgram (Prepared Queries Outcome)

def openingBytes (ctx : Context) := (ctx.proof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length

private theorem openings_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World) (work : Prepared)
    (raw : NativeGoldAccumulatorQueries.families ctx.shape work.queries.bound.first.parameters.width work.queries.compression.pairs = some work.queries.raw)
    (packed : NativeGoldAccumulatorQueries.packed work.queries.raw = some work.queries.packed)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (quota : (parameters b .coefficients).queries.val = 544) (mem : M)
    (start : work.queries.compression.parent.input.length ≤ ctx.parent.input.length+43684) :
    let out := (run (NativeGoldAccumulatorProgram.openings ctx work choose mem) w).run
    let cap := ctx.parent.input.length+openingBytes ctx+644424
    (lastProgress out.1).parent.input.length ≤ cap ∧ (¬Slow out.2 w → out.2.length ≤ 5*openingBytes ctx+98 ∧
      observationWork out.2 ≤ 68908*(cap+81181)+5*openingBytes ctx) := by
  intro out cap
  let calls := NativeGoldAccumulatorProgram.calls ctx work.queries
  let init : Progress M := ⟨work.queries.compression.parent,mem,[]⟩
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel calls init w
  obtain ⟨n,size,roles⟩ := call_inputs ctx b i work.queries raw packed
  change calls.length ≤ 7 at n
  change (calls.map encodedOpening).sum ≤ openingBytes ctx at size
  obtain ⟨growth,paid⟩ := opening_loop_cost trace b quota quiet roles cap (by dsimp only [init,cap]; omega)
  refine ⟨growth,?_⟩
  intro safe
  obtain ⟨h,v⟩ := paid safe
  change out.2.length ≤ 5*(calls.map encodedOpening).sum+14*calls.length at h
  change observationWork out.2 ≤ calls.length*(9844*(cap+81181))+5*(calls.map encodedOpening).sum at v
  have bound := Nat.mul_le_mul_right (9844*(cap+81181)) n
  rw [←Nat.mul_assoc 7 9844] at bound
  exact ⟨by omega,v.trans (Nat.add_le_add bound (Nat.mul_le_mul_left 5 size))⟩

private theorem after_sampling {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World)
    (bound : NativeGoldAccumulatorWire.Bound) (sampled : NativeGoldNttRelationSampling.Result)
    (growth : ∀ c, sampled = .done c → c.parent.input.length ≤ ctx.parent.input.length+43684)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (quota : (parameters b .coefficients).queries.val = 544) (mem : M) :
    let tail := (run (NativeGoldAccumulatorProgram.afterBase ctx bound choose mem sampled) w).run
    let cap := ctx.parent.input.length+openingBytes ctx+644424
    (∀ work r, tail.1 = .verification work r → (lastProgress r).parent.input.length ≤ cap) ∧
      (¬Slow tail.2 w → tail.2.length ≤ 5*openingBytes ctx+98 ∧ observationWork tail.2 ≤ 68908*(cap+81181)+5*openingBytes ctx) := by
  cases sampled with
  | suspended => exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | invalid => exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | done c =>
    dsimp only
    simp only [NativeGoldAccumulatorProgram.afterBase]
    split
    · exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    rename_i raw formed
    split
    · exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    rename_i packed collected
    split <;> try exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    split
    · exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    rename_i expected checked
    split <;> try exact ⟨fun _ _ eq => by contradiction,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    let work : Prepared := ⟨⟨bound,c,raw,packed⟩,expected⟩
    have price := openings_cost ctx b i w work formed collected choose quiet quota mem (growth c rfl)
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine ⟨?_,price.2⟩
    intro actual r eq
    cases eq
    exact price.1

/-- The entire accumulator call, from native context binding through the last attempted batch,
including malformed claims, sampler suspension, identity failure and a stop within an opening. -/
theorem accumulator_cost {M : Type} (ctx : Context) (b : Bundle) (i : Inputs b ctx) (w : World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (quota : (parameters b .coefficients).queries.val = 544) (mem : M) :
    let full := (run (NativeGoldAccumulatorProgram.program ctx choose mem) w).run
    let B := openingBytes ctx
    let cap := ctx.parent.input.length+B+644424
    (∀ work r, full.1 = .verification work r → (lastProgress r).parent.input.length ≤ cap) ∧
      (¬Slow full.2 w → full.2.length ≤ 5*B+409 ∧ observationWork full.2 ≤ 70000*(cap+81181)+5*B) := by
  intro full B cap
  have front := binding_cost ctx b i w
  dsimp only [full,NativeGoldAccumulatorProgram.program]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases got : (bindingRun ctx w).1 with
  | none =>
    dsimp only [bindingRun] at got
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine ⟨fun _ _ eq => by contradiction,?_⟩
    intro _
    change (bindingRun ctx w).2.length ≤ _ ∧ observationWork (bindingRun ctx w).2 ≤ _
    dsimp only [cap]; exact ⟨by omega,by omega⟩
  | some bound =>
    have origin := binding_growth ctx b i w bound got
    have geom := ClassicalGoldRoleBundle.stage_geometry b .coefficients
    have four : bound.first.parameters.width.val = 4 := origin.1 ▸ geom.2.1
    have vars : bound.first.parameters.numVariables.val = 19 := origin.1 ▸ geom.1
    let middle := (run (NativeGoldAccumulatorProgram.queryProgram ctx bound) w).run
    let tail := (run (NativeGoldAccumulatorProgram.afterBase ctx bound choose mem middle.1) w).run
    have sampler := sampling_cost bound.first.parameters.width ctx.fieldFuel bound.first.parameters.numVariables.val
      ⟨bound.parent,[]⟩ w four (ctx.parent.input.length+43684) (by dsimp only; omega)
    change (∀ c, middle.1 = .done c → c.parent.input.length = bound.parent.input.length+306*bound.first.parameters.numVariables.val) ∧
      (¬Slow middle.2 w → middle.2.length ≤ bound.first.parameters.numVariables.val*16 ∧
      observationWork middle.2 ≤ bound.first.parameters.numVariables.val*(16*(ctx.parent.input.length+43684+171)+310)) at sampler
    rw [vars] at sampler
    have later := after_sampling ctx b i w bound middle.1 (fun c h => by have := sampler.1 c h; omega) choose quiet quota mem
    change (∀ work r, tail.1 = .verification work r → (lastProgress r).parent.input.length ≤ cap) ∧
      (¬Slow tail.2 w → tail.2.length ≤ 5*B+98 ∧ observationWork tail.2 ≤ 68908*(cap+81181)+5*B) at later
    dsimp only [bindingRun] at got
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    refine ⟨later.1,?_⟩
    change ¬Slow ((bindingRun ctx w).2++(middle.2++tail.2)) w → _
    intro safe
    have s := safe_of_subset safe (List.subset_append_right ..)
    obtain ⟨h,v⟩ := sampler.2 (safe_of_subset s (List.subset_append_left ..))
    obtain ⟨n,u⟩ := later.2 (safe_of_subset s (List.subset_append_right ..))
    change ((bindingRun ctx w).2++(middle.2++tail.2)).length ≤ _ ∧ observationWork ((bindingRun ctx w).2++(middle.2++tail.2)) ≤ _
    rw [List.length_append,List.length_append,join,join]
    dsimp only [cap] at *
    exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorCost
