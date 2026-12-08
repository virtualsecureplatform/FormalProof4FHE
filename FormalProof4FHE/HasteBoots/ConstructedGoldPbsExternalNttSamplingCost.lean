module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost
open NativeGoldNttRelationWire (Shape Proof Bound binding folded append rowVariables coefficientVariables)
open NativeGoldNttRelationSampling (Compression Request Prepared sample compressionRequest compress rowRequest)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open ConstructedGoldPbsExternalOpeningVolume (prime_volume prime_finished_size prime_key_size)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem join (a b : List Observation) : observationWork (a++b) = observationWork a+observationWork b := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]; omega

def foldedBytes (proof : Proof) := (NativeLookupRequestWire.tableCodec.encode proof.coefficients).length+
  (NativeLookupRequestWire.tableCodec.encode proof.evaluations).length

theorem folded_size (t : Transcript) (p : Proof) :
    (folded t p).input.length = t.input.length+foldedBytes p+46 := by
  simp only [folded,foldedBytes,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
  have : (NativeTranscript.utf8 "packed NTT folded polynomials").length = 29 := by decide +kernel
  change t.input.length+(17+_+(_+_)) = _
  omega

theorem binding_growth (tables : Tables) (t : Transcript) (shape : Shape) (co ev : Oracle Stored)
    (w : World) (bound : Bound) (ok : (run (binding tables t shape co ev) w).run.1 = some bound) :
    bound.parent.input.length ≤ t.input.length+350 := by
  have facts := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ _ _ ok
  rw [facts.2.2.2.2.2]
  simp only [append,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length,
    NativeGoldNttRelationWire.payload,NativeGoldNttRelationWire.shape_encode,List.length_ofFn]
  have a := NativeUsizeMessage.encode_length shape.polynomialSize
  have b := NativeUsizeMessage.encode_length shape.width
  have c := NativeUsizeMessage.encode_length shape.numPolynomials
  have d := NativeUsizeMessage.encode_length (NativeGoldSolinas.raw bound.root)
  have label : (NativeTranscript.utf8 "packed tensor NTT v2").length = 20 := by decide +kernel
  have modulus : (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length = 21 := by decide +kernel
  change t.input.length+(17+(NativeTranscript.utf8 "packed tensor NTT v2").length+
    ((NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length+
    ((_+(_+_)) + ((NativeUsizeMessage.encode (NativeGoldSolinas.raw bound.root)).length+(64+(64+(64+64))))))) ≤ _
  omega

theorem binding_cost (tables : Tables) (t : Transcript) (shape : Shape) (co ev : Oracle Stored) (w : World)
    (coSize : (NativeGoldPbsParameters.contextInput co.parameters).length ≤ 512)
    (evSize : (NativeGoldPbsParameters.contextInput ev.parameters).length ≤ 512) :
    let log := (run (binding tables t shape co ev) w).run.2
    log.length ≤ 2 ∧ observationWork log ≤ 1026 := by
  unfold binding
  split <;> try exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  split <;> try exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldPbsParameters.context_exact,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append]
  refine ⟨Nat.le_refl 2,?_⟩
  change 2+((NativeGoldPbsParameters.contextInput co.parameters).length+((NativeGoldPbsParameters.contextInput ev.parameters).length+0)) ≤ _
  omega

private theorem compression_phase (t : Transcript) (fuel : ℕ) (shape : Shape) (width : shape.width.val = 4) (w : World) :
    let log := (run (sample fuel (compressionRequest shape t)) w).run.2
    ¬Slow log w → log.length ≤ 16 ∧ observationWork log ≤ 16*(t.input.length+166)+310 := by
  intro log safe
  let label := NativeTranscript.utf8 "packed NTT coefficient compression"
  have size : label.length = 34 := by decide +kernel
  have H := ConstructedGoldPbsExternalOpeningCost.field_count (NativePrimeRequest.prepare t .vector) label shape.width.val fuel w safe
  have V := prime_volume t label shape.width fuel w safe
  change log.length ≤ attempts shape.width.val+3 at H
  change observationWork log ≤ (attempts shape.width.val+3)*(t.input.length+132+label.length)+2*(35+8*(attempts shape.width.val+2)) at V
  rw [width,size] at V
  rw [width] at H
  have a : attempts 4 = 13 := by decide
  rw [a,Nat.add_assoc t.input.length] at V
  exact ⟨H,V⟩

private theorem compression_growth (shape : Shape) (fuel : ℕ) (w : World) (before after : Compression) (count : ℕ)
    (ok : (run (compress shape fuel count before) w).run.1 = .done after) :
    after.parent.input.length = before.parent.input.length+count*296 := by
  have trace := NativeGoldNttRelationSampling.compress_trace shape fuel count before w
  generalize (run (compress shape fuel count before) w).run.1 = result,
    (run (compress shape fuel count before) w).run.2 = log at trace ok
  induction trace with
  | done => cases ok; omega
  | stopped _ old status ls ran result stop =>
    split at stop <;> first | contradiction | (rw [stop] at ok; contradiction)
  | passed _ old middle status ls later result ran advanced tail ih =>
    obtain ⟨s,next,_,h,_,rfl⟩ := NativeGoldNttRelationSampling.step_spec _ _ _ _ advanced
    have grown := prime_finished_size old.parent _ shape.width fuel w s next ((congrArg Prod.fst ran).trans h)
    have len : (NativeTranscript.utf8 "packed NTT coefficient compression").length = 34 := by decide +kernel
    change next.input.length = old.parent.input.length+228+2*(NativeTranscript.utf8 "packed NTT coefficient compression").length at grown
    have continued := ih ok
    change after.parent.input.length = next.input.length+_*296 at continued
    omega

theorem compression_cost (shape : Shape) (fuel count : ℕ) (before : Compression) (w : World)
    (width : shape.width.val = 4) :
    let log := (run (compress shape fuel count before) w).run.2
    ¬Slow log w → log.length ≤ count*16 ∧
      observationWork log ≤ count*(16*(before.parent.input.length+296*count+166)+310) := by
  dsimp only
  have trace := NativeGoldNttRelationSampling.compress_trace shape fuel count before w
  generalize (run (compress shape fuel count before) w).run.1 = result,
    (run (compress shape fuel count before) w).run.2 = log at trace ⊢
  induction trace with
  | done => exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  | stopped n old status ls ran result stop =>
    intro safe
    have one := compression_phase old.parent fuel shape width w
    rw [show (run (sample fuel (compressionRequest shape old.parent)) w).run.2 = ls from congrArg Prod.snd ran] at one
    obtain ⟨h,v⟩ := one safe
    rw [Nat.succ_mul n 16]
    constructor
    · omega
    · apply v.trans
      rw [Nat.succ_mul n]
      apply Nat.le_trans _ (Nat.le_add_left ..)
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_right (Nat.le_add_right ..) _
  | passed n old middle status ls later result ran advanced tail ih =>
    intro safe
    have one := compression_phase old.parent fuel shape width w
    rw [show (run (sample fuel (compressionRequest shape old.parent)) w).run.2 = ls from congrArg Prod.snd ran] at one
    obtain ⟨h,v⟩ := one (safe_of_subset safe (List.subset_append_left ..))
    obtain ⟨hh,vv⟩ := ih (safe_of_subset safe (List.subset_append_right ..))
    obtain ⟨s,next,_,completed,_,rfl⟩ := NativeGoldNttRelationSampling.step_spec _ _ _ _ advanced
    have grown := prime_finished_size old.parent _ shape.width fuel w s next ((congrArg Prod.fst ran).trans completed)
    have len : (NativeTranscript.utf8 "packed NTT coefficient compression").length = 34 := by decide +kernel
    change next.input.length = old.parent.input.length+228+2*(NativeTranscript.utf8 "packed NTT coefficient compression").length at grown
    change observationWork later ≤ n*(16*(next.input.length+296*n+166)+310) at vv
    have eq : next.input.length+296*n+166 = old.parent.input.length+296*(n+1)+166 := by omega
    rw [eq] at vv
    rw [join,List.length_append,Nat.succ_mul n 16,Nat.succ_mul n]
    exact ⟨by omega,by omega⟩


/-- Rows and coefficient compressions use a fixed-size receipt per finished
phase, independent of the number of rejected words. -/
theorem prepared_growth (ctx : NativeGoldNttRelationProgram.Context) (work : Prepared) (w : World)
    (ok : (run (NativeGoldNttRelationProgram.sampling ctx) w).run.1 = .prepared work)
    (vars : coefficientVariables ctx.shape = 8) :
    work.compression.parent.input.length ≤ ctx.parent.input.length+foldedBytes ctx.proof+3054 := by
  obtain ⟨bound,r,done,_,_,compressed,_⟩ := NativeGoldNttRelationSampling.program_origin _ _ _ _ _ _ _ _ _ ok
  have start := binding_growth _ _ _ _ _ _ _ bound
  obtain ⟨before,label,_⟩ := NativeGoldNttRelationSampling.rowRequest_spec _ _ _ r
  have row := prime_finished_size _ _ _ _ _ _ _ done
  change work.rows.after.input.length = work.rows.request.before.input.length+228+2*work.rows.request.label.length at row
  rw [before,label] at row
  have name : (NativeTranscript.utf8 "packed NTT atomic row points v2").length = 31 := by decide +kernel
  have growth := compression_growth _ _ _ _ _ _ compressed
  change work.compression.parent.input.length = (folded work.rows.after ctx.proof).input.length+coefficientVariables ctx.shape*296 at growth
  rw [folded_size,vars] at growth
  omega

private theorem after_rows_cost (tables : Tables) (shape : Shape) (proof : Proof) (fuel : ℕ) (bound : Bound) (r : Request)
    (w : World) (width : shape.width.val = 4) (vars : coefficientVariables shape = 8)
    (requested : rowRequest shape bound = some r) (status : NativeFieldVector.Status)
    (done : (run (sample fuel r) w).run.1 = status) :
    let log := (run (NativeGoldNttRelationSampling.afterRows tables shape proof fuel bound r status) w).run.2
    ¬Slow log w → log.length ≤ 128 ∧ observationWork log ≤
      8*(16*(bound.parent.input.length+foldedBytes proof+2870)+310) := by
  cases status with
  | suspended s => exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  | finished s t =>
    obtain ⟨parent,label,_⟩ := NativeGoldNttRelationSampling.rowRequest_spec _ _ _ requested
    have bytes := prime_finished_size r.before r.label r.count fuel w s t done
    rw [parent,label] at bytes
    have name : (NativeTranscript.utf8 "packed NTT atomic row points v2").length = 31 := by decide +kernel
    dsimp only
    simp only [NativeGoldNttRelationSampling.afterRows]
    split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
    split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    intro safe
    have cost := compression_cost shape fuel _ ⟨folded t proof,[]⟩ w width safe
    dsimp only at cost
    rw [vars,folded_size] at cost
    rw [name] at bytes
    refine ⟨by simpa only [vars] using cost.1,?_⟩
    rw [vars]
    exact cost.2.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (by omega)) _))

theorem sampling_cost_le (ctx : NativeGoldNttRelationProgram.Context) (w : World)
    (width : ctx.shape.width.val = 4) (rows : rowVariables ctx.shape ≤ 11) (vars : coefficientVariables ctx.shape = 8)
    (coSize : (NativeGoldPbsParameters.contextInput ctx.coefficients.parameters).length ≤ 512)
    (evSize : (NativeGoldPbsParameters.contextInput ctx.evaluations.parameters).length ≤ 512) :
    let P := ctx.parent.input.length
    let F := foldedBytes ctx.proof
    let log := (run (NativeGoldNttRelationProgram.sampling ctx) w).run.2
    ¬Slow log w → log.length ≤ 188 ∧ observationWork log ≤
      1026+58*(P+513)+982+8*(16*(P+F+3220)+310) := by
  intro P F
  let pre := (run (binding ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations) w).run
  have fixed := binding_cost ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations w coSize evSize
  change pre.2.length ≤ 2 ∧ observationWork pre.2 ≤ 1026 at fixed
  dsimp only
  simp only [NativeGoldNttRelationProgram.sampling,NativeGoldNttRelationSampling.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases ready : pre.1 with
  | none =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; intro _
    exact ⟨fixed.1.trans (by decide),fixed.2.trans (by omega)⟩
  | some bound =>
    simp only
    cases requested : rowRequest ctx.shape bound with
    | none =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; intro _
      exact ⟨fixed.1.trans (by decide),fixed.2.trans (by omega)⟩
    | some r =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      let trial := (run (sample ctx.fieldFuel r) w).run
      let tail := (run (NativeGoldNttRelationSampling.afterRows ctx.tables ctx.shape ctx.proof ctx.fieldFuel bound r trial.1) w).run.2
      change ¬Slow (pre.2++(trial.2++tail)) w → (pre.2++(trial.2++tail)).length ≤ _ ∧ observationWork (pre.2++(trial.2++tail)) ≤ _
      intro safe
      have sub := safe_of_subset safe (List.subset_append_right pre.2 (trial.2++tail))
      have rowSafe := safe_of_subset sub (List.subset_append_left trial.2 tail)
      have tailSafe := safe_of_subset sub (List.subset_append_right trial.2 tail)
      have begin := binding_growth _ _ _ _ _ _ _ ready
      change bound.parent.input.length ≤ P+350 at begin
      obtain ⟨parent,label,count⟩ := NativeGoldNttRelationSampling.rowRequest_spec _ _ _ requested
      have n : r.count.val ≤ 44 := by rw [count,width]; omega
      have len : r.label.length = 31 := by rw [label]; decide +kernel
      have H := ConstructedGoldPbsExternalOpeningCost.field_count (NativePrimeRequest.prepare r.before .vector) r.label r.count.val ctx.fieldFuel w rowSafe
      have V := prime_volume r.before r.label r.count ctx.fieldFuel w rowSafe
      change trial.2.length ≤ attempts r.count.val+3 at H
      change observationWork trial.2 ≤ (attempts r.count.val+3)*(r.before.input.length+132+r.label.length)+2*(35+8*(attempts r.count.val+2)) at V
      have tries : attempts r.count.val ≤ 55 := by unfold attempts; omega
      have rowCount : trial.2.length ≤ 58 := by omega
      have rowVolume := V.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right tries 3))
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.add_le_add_right tries 2)) _)))
      rw [parent,len] at rowVolume
      change observationWork trial.2 ≤ 58*(bound.parent.input.length+132+31)+982 at rowVolume
      have later := after_rows_cost _ _ _ _ _ _ w width vars requested trial.1 rfl tailSafe
      change tail.length ≤ 128 ∧ observationWork tail ≤ 8*(16*(bound.parent.input.length+F+2870)+310) at later
      simp only [join,List.length_append]
      constructor <;> omega

/-- Complete sampler used by the first 17 row-tensor transform children.
Both coefficient/evaluation parameter checks, partial row reads and early
rejections of the folded polynomials are covered. -/
theorem sampling_cost (ctx : NativeGoldNttRelationProgram.Context) (w : World)
    (width : ctx.shape.width.val = 4) (rows : rowVariables ctx.shape = 11) (vars : coefficientVariables ctx.shape = 8)
    (coSize : (NativeGoldPbsParameters.contextInput ctx.coefficients.parameters).length ≤ 512)
    (evSize : (NativeGoldPbsParameters.contextInput ctx.evaluations.parameters).length ≤ 512) :
    let P := ctx.parent.input.length
    let F := foldedBytes ctx.proof
    let log := (run (NativeGoldNttRelationProgram.sampling ctx) w).run.2
    ¬Slow log w → log.length ≤ 188 ∧ observationWork log ≤
      1026+58*(P+513)+982+8*(16*(P+F+3220)+310) := by
  exact sampling_cost_le ctx w width rows.le vars coSize evSize

open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open NativeGoldPbsNttLoop (Item Call)

private theorem folded_packet (p : Packet Unit) (proof : Proof) (member : proof ∈ p.proof.payload.ntt.val) :
    foldedBytes proof ≤ (requestCodec.encode p).length := by
  have part := ConstructedGoldPbsExternalZeroGrowth.member_bytes NativeGoldNttRelationWire.proofCodec.encode _ _ member
  have tables : foldedBytes proof ≤ (NativeGoldNttRelationWire.proofCodec.encode proof).length := by
    simp only [foldedBytes,NativeGoldNttRelationWire.proofCodec,NativeGoldNttRelationWire.proofEquiv,
      NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]
    omega
  apply (tables.trans part).trans
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

private theorem first_volume {P F b : ℕ} (parent : P ≤ 2*b+410215) (tables : F ≤ b) :
    1026+58*(P+513)+982+8*(16*(P+F+3220)+310) ≤
      1026+58*(2*b+410728)+982+8*(16*(3*b+413435)+310) := by omega

/-- Price the sampler that the outer byte verifier starts at its first NTT
slot, including on a child which subsequently suspends or rejects. -/
theorem first_sampling_cost {M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof M)
    (roots : Roots) (p : Packet Unit) (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : Shape) (result : NativeGoldPbsNttLoop.Result M) (item : Item) (rest : List Item)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching).inner =
      publicSetup roots) (id : ctx.id = roots.id) (statement : ctx.statement = p.statement) (payload : ctx.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx mem) w).run.1 = .verification prior shape result)
    (first : ConstructedGoldClassicalNttEntry.items ctx = item::rest)
    (profile : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544) :
    let b := (requestCodec.encode p).length
    let call : Call := ⟨0,item.1.1,item.1.2,item.2⟩
    let child := call.context ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.runtime.workerFuel prior.progress.parent
    let log := (run (NativeGoldNttRelationProgram.sampling child) w).run.2
    ¬Slow log w → log.length ≤ 188 ∧ observationWork log ≤
      1026+58*(2*b+410728)+982+8*(16*(3*b+413435)+310) := by
  intro b call child log safe
  have origin := ConstructedGoldClassicalNttEntry.program_origin _ _ _ _ _ _ entered
  have reached : ConstructedGoldClassicalNttEntry.handoff (run (ConstructedGoldClassicalNttEntry.prefixProgram ctx mem) w).run.1 = some prior := by
    rw [origin.1]; rfl
  have size := ConstructedGoldPbsExternalNttParent.handoff_parent ctx roots p mem w prior setup id statement payload reached
  dsimp only at size
  rw [profile,Nat.add_assoc (2*_)] at size
  change prior.progress.parent.input.length ≤ 2*b+410215 at size
  have geometry := ConstructedGoldClassicalNttEntry.initialized_shape _ _ _ _ _ _ entered
  have member : item ∈ ConstructedGoldClassicalNttEntry.items ctx := first ▸ List.mem_cons_self
  have pair := List.of_mem_zip member
  have roles := List.of_mem_zip pair.1
  obtain ⟨_,_,co⟩ := List.mem_map.mp roles.1
  obtain ⟨_,_,ev⟩ := List.mem_map.mp roles.2
  have coSize := ConstructedGoldPbsSetupInputLengths.context_bytes ctx.bundle .coefficients
  have evSize := ConstructedGoldPbsSetupInputLengths.context_bytes ctx.bundle .evaluations
  have bytes := pair.2
  rw [payload] at bytes
  have foldedSize := folded_packet p item.2 bytes
  change foldedBytes item.2 ≤ b at foldedSize
  have cost := sampling_cost child w geometry.2.1 geometry.2.2.2.1 geometry.2.2.2.2
    (by change (NativeGoldPbsParameters.contextInput item.1.1.parameters).length ≤ 512; rw [←co]; exact coSize)
    (by change (NativeGoldPbsParameters.contextInput item.1.2.parameters).length ≤ 512; rw [←ev]; exact evSize) safe
  change log.length ≤ 188 ∧ observationWork log ≤
    1026+58*(prior.progress.parent.input.length+513)+982+8*(16*(prior.progress.parent.input.length+foldedBytes item.2+3220)+310) at cost
  exact ⟨cost.1,cost.2.trans (first_volume size foldedSize)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttSamplingCost
