module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
public import FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHeaderCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeGoldPbsParameters (contextInput retained)
open NativeTranscript (Transcript Observation)
open NativeGoldRadixBinding (Bound originalSources)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ClassicalGoldRoleBundle (Bundle parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Sources (b : Bundle) (i : NativeGoldRadixBinding.Input) : Prop where
  digits : i.digits.val.length ≤ 8
  source : i.source.parameters = parameters b .inputs
  borrow : i.borrow = parameters b .borrows
  helper : i.helper = parameters b .helper
  digit : ∀ s ∈ i.digits.val, s.parameters = parameters b .coefficients

theorem prepared_sources {M : Type} (ctx : ConstructedGoldClassicalRadixEntry.Context M) (half : ℕ) (call : NativeGoldPbsRadixLoop.Call)
    (fixed : (ConstructedGoldClassicalRadixEntry.loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1)
    (ok : NativeGoldPbsRadixLoop.prepare (ConstructedGoldClassicalRadixEntry.loopInput ctx) half = some call) :
    Sources ctx.ntt.bundle call.input := by
  obtain ⟨_,length,digits,root,proof,sources,dec,_,_,taken,rfl⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ ok
  rw [fixed,ConstructedGoldPbsExternalVerifier.calibrated_decomposition] at dec
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj dec).symm
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · change sources.val.length ≤ 8
    rw [taken,List.length_take]
    exact Nat.min_le_left ..
  · intro s member
    change s ∈ sources.val at member
    rw [taken] at member
    have original := List.mem_of_mem_drop (List.mem_of_mem_take member)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp original
    rfl

private theorem source_bytes (b : Bundle) (i : NativeGoldRadixBinding.Input) (roles : Sources b i)
    (s : Oracle Stored) (member : s ∈ originalSources i) : (contextInput s.parameters).length ≤ 512 := by
  rcases List.mem_cons.mp member with rfl | digit
  · rw [roles.source]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b .inputs
  · rw [roles.digit _ digit]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b .coefficients

private theorem join (x y : List Observation) : observationWork (x++y) = observationWork x+observationWork y := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]; omega

/-- Price the original radix binding for either role family from the actual
number of digit sources and the three kinds of context input. -/
theorem binding_with_contexts (i : NativeGoldRadixBinding.Input) (t : Transcript) (w : World)
    (sourceSmall : ∀ s ∈ originalSources i, (contextInput s.parameters).length ≤ 512)
    (bo : (contextInput i.borrow).length ≤ 512) (he : (contextInput i.helper).length ≤ 512) :
    let log := (run (NativeGoldRadixBinding.binding t i) w).run.2
    log.length ≤ i.digits.val.length+3 ∧ observationWork log ≤ 513*(i.digits.val.length+3) := by
  have source := ConstructedGoldPbsExternalHadamardCost.context_cost _ w sourceSmall
  have n : (originalSources i).length = i.digits.val.length+1 := rfl
  dsimp only at source ⊢
  unfold NativeGoldRadixBinding.binding
  cases NativeGoldRadixBinding.geometry i with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some g =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (originalSources i)) w).run.1 with
    | none =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨by omega,by omega⟩
    | some keys =>
      dsimp only
      split
      · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldPbsParameters.context_exact,
          run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append,List.length_append,join]
        constructor
        · change _+2 ≤ i.digits.val.length+3; omega
        · change _ + (2+((contextInput i.borrow).length+((contextInput i.helper).length+0))) ≤ 513*(i.digits.val.length+3)
          omega
      · simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        exact ⟨by omega,by omega⟩

theorem binding_cost (b : Bundle) (i : NativeGoldRadixBinding.Input) (roles : Sources b i) (t : Transcript) (w : World) :
    let log := (run (NativeGoldRadixBinding.binding t i) w).run.2
    log.length ≤ 11 ∧ observationWork log ≤ 5643 := by
  have price := binding_with_contexts i t w (source_bytes b i roles)
    (roles.borrow ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .borrows)
    (roles.helper ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .helper)
  have n := roles.digits
  exact ⟨price.1.trans (by omega),price.2.trans (by omega)⟩

theorem binding_source_growth (i : NativeGoldRadixBinding.Input) (t : Transcript) (w : World) (out : Bound)
    (ok : (run (NativeGoldRadixBinding.binding t i) w).run.1 = some out) :
    out.parent.input.length ≤ t.input.length+458+128*i.digits.val.length := by
  have origin := NativeGoldRadixBinding.binding_origin t i w out ok
  have keys := NativeSharedLookupParent.contexts_length _ _ _ _ origin.2.1
  have bytes := NativeGoldRadixPrefixExtension.payload_length i out.borrowContext out.helperContext out.keys
  change out.keys.val.length = i.digits.val.length+1 at keys
  rw [origin.2.2.2.2]
  simp only [NativeGoldRadixBinding.shared,NativeGoldRadixBinding.append,NativeTranscript.appendBytes,NativeTranscript.absorb,
    List.length_append,TranscriptFrame.encode_length,List.length_nil]
  have labels : (NativeTranscript.utf8 "packed canonical shared radix decomposition v1").length +
      (NativeTranscript.utf8 "packed canonical backend radix decomposition v1").length ≤ 93 := by decide +kernel
  omega

theorem binding_growth (b : Bundle) (i : NativeGoldRadixBinding.Input) (roles : Sources b i) (t : Transcript) (w : World) (out : Bound)
    (ok : (run (NativeGoldRadixBinding.binding t i) w).run.1 = some out) :
    out.parent.input.length ≤ t.input.length+1482 := by
  have paid := binding_source_growth i t w out ok
  have n := roles.digits
  omega

theorem assembly_bounds (b : Bundle) (i : NativeGoldRadixBinding.Input) (roles : Sources b i) (t : Transcript) (w : World)
    (bound : Bound) (ok : (run (NativeGoldRadixBinding.binding t i) w).run.1 = some bound)
    (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) (a : NativeGoldRadixConstruction.Assembly)
    (built : NativeGoldRadixConstruction.assemble i bound roots = some a) :
    a.parent.input.length ≤ t.input.length+2128 ∧ a.linear.val.length ≤ 18 ∧
      a.linear.val.head? = some i.source ∧ ∀ s ∈ a.linear.val, (contextInput s.parameters).length ≤ 512 := by
  have g := binding_growth b i roles t w bound ok
  have actual := NativeGoldRadixBinding.binding_origin t i w bound ok
  have digits := (NativeGoldRadixBinding.geometry_spec _ _ actual.1).2.1
  have eight := roles.digits
  obtain ⟨count,borrow,linear,_,parent⟩ := NativeGoldRadixConstruction.assemble_spec _ _ _ _ built
  have wire := NativeGoldSetupFrameSize.roots_length roots
  have label : (NativeTranscript.utf8 "packed canonical decomposition borrow roots").length ≤ 44 := by decide +kernel
  constructor
  · rw [parent]
    simp only [NativeGoldRadixConstruction.borrowFrame,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
    change bound.parent.input.length+(17+_+(NativeGoldPbsSetupWire.rootsCodec.encode roots).length) ≤ _
    omega
  rw [linear,borrow]
  constructor
  · simp only [List.length_cons,List.length_append,NativeGoldPbsParameters.publicSources,List.length_map]; omega
  refine ⟨rfl,?_⟩
  intro s member
  rcases List.mem_cons.mp member with rfl | later
  · exact source_bytes b i roles _ List.mem_cons_self
  rcases List.mem_append.mp later with digit | br
  · exact source_bytes b i roles _ (List.mem_cons_of_mem _ digit)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp br
    change (contextInput i.borrow).length ≤ 512
    rw [roles.borrow]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b .borrows

open NativeGoldNttRelationSampling (Compression sample)
open NativeGoldLinearProgram (Context Prepared)
open ConstructedGoldPbsExternalRetryRisk (Slow attempts)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalOpeningVolume (prime_finished_size prime_volume)

/-- The common matrix query draws four field words per source variable.
Each completed linear challenge appends exactly 300 bytes. -/
theorem compression_budget (width : NativeUsizeMessage.Usize) (fuel count : ℕ) (before : Compression)
    (w : World) (four : width.val = 4) (limit : ℕ) (room : before.parent.input.length+300*count ≤ limit) :
    let result := (run (NativeGoldLinearSampling.compress width fuel count before) w).run
    (∀ final, result.1 = .done final → final.parent.input.length = before.parent.input.length+300*count) ∧
    (¬Slow result.2 w → result.2.length ≤ count*16 ∧ observationWork result.2 ≤ count*(16*(limit+168)+310)) := by
  dsimp only
  have trace := NativeGoldLinearSampling.compress_trace width fuel count before w
  generalize (run (NativeGoldLinearSampling.compress width fuel count before) w).run.1 = out,
    (run (NativeGoldLinearSampling.compress width fuel count before) w).run.2 = log at trace ⊢
  let label := NativeTranscript.utf8 "packed linear independent challenges"
  have name : label.length = 36 := by decide +kernel
  let K := 16*(limit+168)+310
  change _ ∧ (¬Slow log w → _ ∧ observationWork log ≤ count*K)
  have one (old : Compression) (status : NativeFieldVector.Status) (ls : List Observation)
      (ran : (run (sample fuel (NativeGoldLinearSampling.request width old.parent)) w).run = (status,ls))
      (bounded : ¬Slow ls w) (size : old.parent.input.length ≤ limit) :
      ls.length ≤ 16 ∧ observationWork ls ≤ K := by
    have available : ¬Slow (run (sample fuel (NativeGoldLinearSampling.request width old.parent)) w).run.2 w := by rw [ran]; exact bounded
    have h := ConstructedGoldPbsExternalOpeningCost.field_count (NativePrimeRequest.prepare old.parent .vector) label width.val fuel w available
    have v := prime_volume old.parent label width fuel w available
    change (run (sample fuel (NativeGoldLinearSampling.request width old.parent)) w).run.2.length ≤ attempts width.val+3 at h
    change observationWork (run (sample fuel (NativeGoldLinearSampling.request width old.parent)) w).run.2 ≤
      (attempts width.val+3)*(old.parent.input.length+132+label.length)+2*(35+8*(attempts width.val+2)) at v
    rw [ran,four,name] at v
    rw [ran,four] at h
    rw [Nat.add_assoc old.parent.input.length] at v
    exact ⟨h,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right size _)) _)⟩
  induction trace with
  | done old =>
    exact ⟨fun _ same => by cases same; omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | stopped n old status ls ran result failed =>
    constructor
    · intro final same
      split at failed <;> first | contradiction | (rw [failed] at same; contradiction)
    · intro safe
      obtain ⟨h,v⟩ := one old status ls ran safe (by omega)
      rw [Nat.succ_mul n 16,Nat.succ_mul n K]
      exact ⟨h.trans (Nat.le_add_left ..),v.trans (Nat.le_add_left ..)⟩
  | passed n old middle status ls later result ran advanced _ ih =>
    obtain ⟨state,parent,_,done,_,moved⟩ := NativeGoldNttRelationSampling.step_spec _ _ _ _ advanced
    have growth := prime_finished_size old.parent label width fuel w state parent ((congrArg Prod.fst ran).trans done)
    rw [name] at growth
    have nextSize : middle.parent.input.length = old.parent.input.length+300 := by rw [moved]; dsimp only; omega
    have tail := ih (by omega)
    constructor
    · intro final same
      have last := tail.1 final same
      omega
    · intro safe
      obtain ⟨h,v⟩ := one old status ls ran (safe_of_subset safe (List.subset_append_left ..)) (by omega)
      obtain ⟨hh,vv⟩ := tail.2 (safe_of_subset safe (List.subset_append_right ..))
      rw [List.length_append,join,Nat.succ_mul n 16,Nat.succ_mul n K]
      exact ⟨by omega,(Nat.add_le_add v vv).trans_eq (Nat.add_comm ..)⟩

structure LinearInputs (b : Bundle) (ctx : Context) : Prop where
  count : ctx.sources.val.length ≤ 18
  roles : ∀ s ∈ ctx.sources.val, s.parameters = parameters b .coefficients
  relations : ctx.relations.val.length = 3
  terms : ∀ r ∈ ctx.relations.val, r.val.length ≤ 65

theorem linear_inputs (b : Bundle) (ctx : NativeGoldRadixProgram.Context) (roles : Sources b ctx.input) (w : World)
    (bound : Bound) (ok : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run.1 = some bound)
    (a : NativeGoldRadixConstruction.Assembly) (built : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some a)
    (rs : NativeGoldLinearWire.Relations) (formed : NativeGoldRadixConstruction.relations ctx.input.config = some rs) :
    LinearInputs b (NativeGoldRadixProgram.linearContext ctx a rs) := by
  have assembly := assembly_bounds b ctx.input roles ctx.parent w bound ok ctx.proof.borrowRoots a built
  have linear := NativeGoldRadixConstruction.assemble_spec _ _ _ _ built
  have r := NativeGoldRadixPrefixExtension.relations_size _ _ formed
  refine ⟨assembly.2.1,?_,r.1,r.2⟩
  change ∀ s ∈ a.linear.val, _
  rw [linear.2.2.1,linear.2.1]
  intro s member
  rcases List.mem_cons.mp member with rfl | tail
  · exact roles.source
  rcases List.mem_append.mp tail with d | bor
  · exact roles.digit s d
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp bor
  exact roles.borrow

theorem linear_binding_with_contexts (ctx : Context) (w : World)
    (small : ∀ s ∈ ctx.sources.val, (contextInput s.parameters).length ≤ 512) :
    let log := (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.2
    log.length ≤ ctx.sources.val.length ∧ observationWork log ≤ 513*ctx.sources.val.length := by
  have price := ConstructedGoldPbsExternalHadamardCost.context_cost ctx.sources.val w small
  dsimp only at price ⊢
  unfold NativeGoldLinearWire.binding
  cases ctx.sources.val.head? with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some first =>
    dsimp only
    split
    · simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) w).run.1 with
      | none =>
        simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]; exact ⟨by omega,by omega⟩
      | some keys =>
        dsimp only
        split <;> simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] <;> exact ⟨by omega,by omega⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem linear_binding_cost (b : Bundle) (ctx : Context) (inputs : LinearInputs b ctx) (w : World) :
    let log := (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.2
    log.length ≤ 18 ∧ observationWork log ≤ 9234 := by
  have priced := linear_binding_with_contexts ctx w (fun s h =>
    inputs.roles s h ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b .coefficients)
  exact ⟨priced.1.trans inputs.count,priced.2.trans (Nat.mul_le_mul_left 513 inputs.count)⟩

theorem linear_binding_length (ctx : Context) (w : World) (out : NativeGoldLinearWire.Bound)
    (relations : ctx.relations.val.length = 3) (terms : ∀ r ∈ ctx.relations.val, r.val.length ≤ 65)
    (ok : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 = some out) :
    out.parent.input.length ≤ ctx.parent.input.length+3608+128*ctx.sources.val.length := by
  have origin := NativeGoldLinearWire.binding_origin _ _ _ _ _ ok
  have keys := NativeSharedLookupParent.contexts_length _ _ _ _ origin.2.2.1
  have payload := NativeGoldLinearFrameSize.payload_length out.keys ctx.relations 65 terms
  rw [relations,keys] at payload
  rw [origin.2.2.2]
  simp only [NativeGoldLinearWire.append,NativeTranscript.appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length]
  have label : (NativeTranscript.utf8 "packed canonical linear relations v1").length = 36 := by decide +kernel
  omega

theorem linear_binding_growth (b : Bundle) (ctx : Context) (inputs : LinearInputs b ctx) (w : World) (out : NativeGoldLinearWire.Bound)
    (ok : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 = some out) :
    out.first.parameters = parameters b .coefficients ∧ out.parent.input.length ≤ ctx.parent.input.length+5912 := by
  have origin := NativeGoldLinearWire.binding_origin _ _ _ _ _ ok
  have size := linear_binding_length ctx w out inputs.relations inputs.terms ok
  have n := inputs.count
  exact ⟨inputs.roles _ (List.mem_of_mem_head? origin.1),by omega⟩

theorem linear_query_size (ctx : Context) (w : World) (bound : NativeGoldLinearWire.Bound) (compression : Compression)
    (query : NativeGoldPcsWire.Query) (four : bound.first.parameters.width.val = 4)
    (sampled : (run (NativeGoldLinearProgram.queryProgram ctx bound) w).run.1 = .done compression)
    (packed : NativeGoldPcsWire.fromPairs compression.pairs = some query) :
    (NativeGoldPcsWire.queryCodec.encode query).length ≤ 9+324*bound.first.parameters.numVariables.val := by
  have trace := NativeGoldLinearSampling.compress_trace bound.first.parameters.width ctx.fieldFuel bound.first.parameters.numVariables.val
    ⟨bound.parent,[]⟩ w
  have entries := trace.completed compression sampled
  have requests := trace.requests compression sampled
  have same := NativeGoldPcsWire.fromPairs_spec _ _ packed
  have length : query.val.length = bound.first.parameters.numVariables.val := calc
    _ = query.models.length := (List.length_map ..).symm
    _ = compression.entries.length := by rw [same]; exact List.length_map ..
    _ = bound.first.parameters.numVariables.val := by simpa only [List.length_nil,Nat.zero_add] using entries.1
  have size := CheckedPcsMetadataSize.query_length query 4 (by decide) (by
    intro pair member
    have present : NativeGoldPcsWire.pairModel pair ∈ query.models := List.mem_map_of_mem member
    rw [same] at present
    obtain ⟨e,hit,eq⟩ := List.mem_map.mp present
    have checked := (entries.2 e hit).resolve_left (List.not_mem_nil (a := e))
    have asked := (requests e hit).resolve_left (List.not_mem_nil (a := e))
    have amount := NativePrimeRequest.finished_length _ _ _ _ _ _ _ _ _ checked.1
    have words : e.1.values.length = 4 := by
      rw [NativeGoldNttRelationSampling.Draw.values,List.length_map,amount,asked.2,four]
    have valid := NativeGoldAccumulatorDuplicateMiss.pair_valid _ _ words checked.2
    rw [eq] at valid
    exact valid)
  simpa only [length] using size

open ConstructedGoldPbsExternalOpeningVolume (openingSize transcriptGrowth)
open NativeGoldRelationOpenings (Item Progress Result)

def proofBytes (ctx : Context) := (NativeGoldLinearWire.proofCodec.encode ctx.proof).length

private theorem opening_limits (ctx : Context) (b : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (n queryBytes : ℕ)
    (sources : ctx.sources.val.length ≤ n) (roles : ∀ s ∈ ctx.sources.val, s.parameters = parameters b stage)
    (profile : (parameters b stage).queries.val = 544) (q : NativeGoldPcsWire.Query)
    (size : (NativeGoldPcsWire.queryCodec.encode q).length ≤ queryBytes) :
    let items := NativeGoldLinearProgram.items ctx
    items.length ≤ n ∧ (items.map openingSize).sum ≤ proofBytes ctx ∧
      (items.map (transcriptGrowth q)).sum ≤ n*(queryBytes+5052)+proofBytes ctx ∧
      ∀ i ∈ items, i.1.1.parameters = parameters b stage := by
  intro items
  have role (i : Item) (present : i ∈ items) := roles i.1.1 (List.of_mem_zip (List.of_mem_zip present).1).1
  have count : items.length ≤ n := by
    simp only [items,NativeGoldLinearProgram.items,List.length_zip]
    exact (Nat.min_le_left ..).trans ((Nat.min_le_left ..).trans sources)
  have paid := ConstructedGoldPbsExternalOpeningVolume.wire_sum ctx.sources.val ctx.proof.values.val ctx.proof.openings.val
  have wire : (ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
      (ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length ≤ proofBytes ctx := by
    change _ ≤ ((_ ++ ctx.proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode) ++
      (_ ++ ctx.proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode)).length
    simp only [List.length_append]; omega
  have total := paid.trans wire
  have less (ls : List Item) : (ls.map openingSize).sum ≤
      (ls.map (fun i => (NativeLookupRequestWire.rowCodec.encode i.1.2).length+openingSize i)).sum := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons i rest ih => exact Nat.add_le_add (Nat.le_add_left _ _) ih
  have growth := ConstructedGoldPbsExternalOpeningVolume.growth_sum q items 544 (fun i mem => by rw [role i mem,profile])
  refine ⟨count,(less items).trans total,?_,role⟩
  rw [growth]
  apply Nat.add_le_add _ total
  exact Nat.mul_le_mul count (show (NativeGoldPcsWire.queryCodec.encode q).length+8*544+700 ≤ queryBytes+5052 from by omega)

structure LinearGeometry (b : Bundle) (ctx : Context) (stage : ClassicalGoldRoleBundle.Stage) (n vars : ℕ) : Prop where
  sources : ctx.sources.val.length ≤ n
  roles : ∀ s ∈ ctx.sources.val, s.parameters = parameters b stage
  relations : ctx.relations.val.length = 3
  terms : ∀ r ∈ ctx.relations.val, r.val.length ≤ 65
  arity : (parameters b stage).numVariables.val = vars
  width : (parameters b stage).width.val = 4

private theorem blind_geometry (ctx : Context) (b : Bundle) (inputs : LinearInputs b ctx) :
    LinearGeometry b ctx .coefficients 18 19 :=
  ⟨inputs.count,inputs.roles,inputs.relations,inputs.terms,(ClassicalGoldRoleBundle.stage_geometry b .coefficients).1,
    (ClassicalGoldRoleBundle.stage_geometry b .coefficients).2.1⟩

theorem linear_openings_budget {M : Type} (ctx : Context) (b : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (n vars : ℕ)
    (g : LinearGeometry b ctx stage n vars)
    (profile : (parameters b stage).queries.val = 544) (work : Prepared) (w : World)
    (bound : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 = some work.bound)
    (sampled : (run (NativeGoldLinearProgram.queryProgram ctx work.bound) w).run.1 = .done work.compression)
    (packed : NativeGoldPcsWire.fromPairs work.compression.pairs = some work.query)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) :
    let execution := (run (NativeGoldLinearProgram.openings ctx work choose mem) w).run
    let B := proofBytes ctx
    let P := ctx.parent.input.length
    let extra := 3608+128*n+300*vars+n*((9+324*vars)+5052)
    (∀ final, execution.1 = .done final → final.parent.input.length ≤ P+B+extra) ∧
      (¬Slow execution.2 w → execution.2.length ≤ 5*B+14*n ∧ observationWork execution.2 ≤
        (n*9844)*(P+B+extra)+5*B) := by
  intro execution B P extra
  have origin := NativeGoldLinearWire.binding_origin _ _ _ _ _ bound
  have first := g.roles _ (List.mem_of_mem_head? origin.1)
  have arity : work.bound.first.parameters.numVariables.val = vars := first ▸ g.arity
  have four : work.bound.first.parameters.width.val = 4 := first ▸ g.width
  have init := linear_binding_length ctx w work.bound g.relations g.terms bound
  have lim := opening_limits ctx b stage n (9+324*vars) g.sources g.roles profile work.query
    (by simpa only [arity] using linear_query_size ctx w work.bound work.compression work.query four sampled packed)
  let items := NativeGoldLinearProgram.items ctx
  have growth := (compression_budget work.bound.first.parameters.width ctx.fieldFuel _ ⟨work.bound.parent,[]⟩ w four _ (Nat.le_refl _)).1 work.compression sampled
  change work.compression.parent.input.length = work.bound.parent.input.length+300*work.bound.first.parameters.numVariables.val at growth
  rw [arity] at growth
  have grow : (items.map (transcriptGrowth work.query)).sum ≤ n*((9+324*vars)+5052)+B := lim.2.2.1
  have cap : work.compression.parent.input.length+(items.map (transcriptGrowth work.query)).sum ≤ P+B+extra := by
    have nBound := g.sources
    dsimp only [P,extra]; omega
  constructor
  · intro final done
    have finalSize := ConstructedGoldPbsExternalNttParent.loop_growth ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0 items
      ⟨work.compression.parent,mem,[]⟩ w
    dsimp only at finalSize
    change execution.1 = _ at done
    change (match execution.1 with | .done p | .stopped p _ _ => p.parent).input.length ≤ _ at finalSize
    rw [done] at finalSize
    exact finalSize.trans cap
  · intro safe
    have counts := ConstructedGoldPbsExternalOpeningCost.relation_opening_count ctx.tables work.query ctx.fieldFuel choose quiet ctx.workerFuel
      0 items ⟨work.compression.parent,mem,[]⟩ w (fun i h => (congrArg (fun p => p.width.val) (lim.2.2.2 i h)).le.trans g.width.le) safe
    have price := ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume b ctx.tables work.query ctx.fieldFuel choose quiet ctx.workerFuel
      0 items ⟨work.compression.parent,mem,[]⟩ w (fun i h => ⟨stage,lim.2.2.2 i h⟩) safe
    change execution.2.length ≤ 5*(items.map openingSize).sum+14*items.length at counts
    change observationWork execution.2 ≤ items.length*(9844*(work.compression.parent.input.length+_))+5*(items.map openingSize).sum at price
    have budget := Nat.mul_le_mul lim.1 (Nat.mul_le_mul_left 9844 cap)
    rw [←Nat.mul_assoc n 9844] at budget
    have count : items.length ≤ n := lim.1
    have paid : (items.map openingSize).sum ≤ B := lim.2.1
    exact ⟨by omega,price.trans (Nat.add_le_add budget (Nat.mul_le_mul_left _ lim.2.1))⟩

private theorem openings_budget {M : Type} (ctx : Context) (b : Bundle) (inputs : LinearInputs b ctx)
    (profile : (parameters b .coefficients).queries.val = 544) (work : Prepared) (w : World)
    (bound : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 = some work.bound)
    (sampled : (run (NativeGoldLinearProgram.queryProgram ctx work.bound) w).run.1 = .done work.compression)
    (packed : NativeGoldPcsWire.fromPairs work.compression.pairs = some work.query)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) :
    let execution := (run (NativeGoldLinearProgram.openings ctx work choose mem) w).run
    let B := proofBytes ctx
    let P := ctx.parent.input.length
    (∀ final, execution.1 = .done final → final.parent.input.length ≤ P+B+213518) ∧
      (¬Slow execution.2 w → execution.2.length ≤ 5*B+252 ∧ observationWork execution.2 ≤
        177192*(P+B+213518)+5*B) := by
  exact linear_openings_budget ctx b .coefficients 18 19 (blind_geometry ctx b inputs) profile work w bound sampled packed choose quiet mem

theorem linear_after_query_budget {M : Type} (ctx : Context) (b : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (n vars : ℕ)
    (g : LinearGeometry b ctx stage n vars)
    (profile : (parameters b stage).queries.val = 544) (bound : NativeGoldLinearWire.Bound) (w : World)
    (checked : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 = some bound)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M)
    (result : NativeGoldNttRelationSampling.Result) (sampled : (run (NativeGoldLinearProgram.queryProgram ctx bound) w).run.1 = result) :
    let log := (run (NativeGoldLinearProgram.afterQuery ctx bound choose mem result) w).run.2
    ¬Slow log w → log.length ≤ 5*proofBytes ctx+14*n ∧ observationWork log ≤
      (n*9844)*(ctx.parent.input.length+proofBytes ctx+(3608+128*n+300*vars+n*((9+324*vars)+5052)))+5*proofBytes ctx := by
  cases result with
  | suspended => exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  | invalid => exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
  | done progress =>
    dsimp only
    simp only [NativeGoldLinearProgram.afterQuery]
    cases built : NativeGoldPcsWire.fromPairs progress.pairs with
    | none => exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some q =>
      dsimp only
      split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
      split <;> try exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact (linear_openings_budget ctx b stage n vars g profile ⟨bound,progress,q⟩ w checked sampled built choose quiet mem).2

/-- Original linear verifier, priced by the actual role geometry and number of sources. -/
theorem linear_program_budget {M : Type} (ctx : Context) (b : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (n vars : ℕ) (g : LinearGeometry b ctx stage n vars) (w : World) (profile : (parameters b stage).queries.val = 544)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) :
    let log := (run (NativeGoldLinearProgram.program ctx choose mem) w).run.2
    let P := ctx.parent.input.length
    let B := proofBytes ctx
    let start := 3608+128*n+300*vars
    let extra := start+n*((9+324*vars)+5052)
    ¬Slow log w → log.length ≤ n+vars*16+(5*B+14*n) ∧ observationWork log ≤
      513*n+vars*(16*(P+start+168)+310)+((n*9844)*(P+B+extra)+5*B) := by
  have paid := linear_binding_with_contexts ctx w (fun s h => g.roles s h ▸ ConstructedGoldPbsSetupInputLengths.context_bytes b stage)
  have pre := And.intro (paid.1.trans g.sources) (paid.2.trans (Nat.mul_le_mul_left 513 g.sources))
  dsimp only
  simp only [NativeGoldLinearProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  cases ready : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.1 with
  | none =>
    simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact fun _ => ⟨by omega,by omega⟩
  | some bound =>
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    let log := (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) w).run.2
    let middle := (run (NativeGoldLinearProgram.queryProgram ctx bound) w).run
    let last := (run (NativeGoldLinearProgram.afterQuery ctx bound choose mem middle.1) w).run.2
    change ¬Slow (log++(middle.2++last)) w → _ ∧ _
    intro safe
    have tail := safe_of_subset safe (List.subset_append_right log (middle.2++last))
    have init := linear_binding_length ctx w bound g.relations g.terms ready
    have first := g.roles _ (List.mem_of_mem_head? (NativeGoldLinearWire.binding_origin _ _ _ _ _ ready).1)
    have arity : bound.first.parameters.numVariables.val = vars := first ▸ g.arity
    have four : bound.first.parameters.width.val = 4 := first ▸ g.width
    have price := (compression_budget bound.first.parameters.width ctx.fieldFuel _ ⟨bound.parent,[]⟩ w four
      (ctx.parent.input.length+(3608+128*n+300*vars)) (by have ns := g.sources; dsimp only; omega)).2
      (safe_of_subset tail (List.subset_append_left middle.2 last))
    change middle.2.length ≤ bound.first.parameters.numVariables.val*16 ∧ observationWork middle.2 ≤
      bound.first.parameters.numVariables.val*(16*(_+168)+310) at price
    rw [arity] at price
    have later := linear_after_query_budget ctx b stage n vars g profile bound w ready choose quiet mem middle.1 rfl
      (safe_of_subset tail (List.subset_append_right middle.2 last))
    change last.length ≤ _ ∧ observationWork last ≤ _ at later
    change log.length ≤ n ∧ observationWork log ≤ 513*n at pre
    change (log++(middle.2++last)).length ≤ _ ∧ observationWork (log++(middle.2++last)) ≤ _
    simp only [List.length_append,join]
    exact ⟨by omega,by omega⟩

private theorem linear_allowance (P B : ℕ) :
    322+(5*B+252) ≤ 5*B+574 ∧
      9234+19*(16*(P+11612+168)+310)+(177192*(P+B+213518)+5*B) ≤ 180000*(P+B+214000)+5*B := by
  constructor <;> omega

/-- The entire 19-variable radix linear verifier, including rejected claims
and partially run openings. Each of its at most 18 openings is charged to
the submitted linear proof once. -/
theorem linear_cost {M : Type} (ctx : Context) (b : Bundle) (inputs : LinearInputs b ctx) (w : World)
    (profile : (parameters b .coefficients).queries.val = 544) (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) :
    let log := (run (NativeGoldLinearProgram.program ctx choose mem) w).run.2
    ¬Slow log w → log.length ≤ 5*proofBytes ctx+574 ∧ observationWork log ≤
      180000*(ctx.parent.input.length+proofBytes ctx+214000)+5*proofBytes ctx := by
  intro log safe
  obtain ⟨h,v⟩ := linear_program_budget ctx b .coefficients 18 19 (blind_geometry ctx b inputs) w profile choose quiet mem safe
  let P := ctx.parent.input.length
  let B := proofBytes ctx
  change log.length ≤ 322+(5*B+252) at h
  change observationWork log ≤ 9234+19*(16*(P+11612+168)+310)+(177192*(P+B+213518)+5*B) at v
  exact ⟨h.trans (linear_allowance P B).1,v.trans (linear_allowance P B).2⟩

theorem linear_growth {M : Type} (ctx : Context) (b : Bundle) (inputs : LinearInputs b ctx) (w : World)
    (profile : (parameters b .coefficients).queries.val = 544) (choose : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (choose p ws m) w).run.2 = []) (mem : M) (work : Prepared) (final : Progress M)
    (ok : (run (NativeGoldLinearProgram.program ctx choose mem) w).run.1 = .verification work (.done final)) :
    final.parent.input.length ≤ ctx.parent.input.length+proofBytes ctx+213518 := by
  have origin := NativeGoldLinearProgram.program_origin _ _ _ _ _ _ ok
  exact (openings_budget ctx b inputs profile work w origin.1 origin.2.1 origin.2.2.1 choose quiet mem).1 final origin.2.2.2.2.2

open NativeGoldRadixProgram (linearContext lookupContext)

def linearProofBytes (p : NativeGoldRadixProgram.Proof) := (NativeGoldLinearWire.proofCodec.encode p.linear).length

/-- This suffix is the executed lookup with its original scheduler and
memory. Early radix exits have an empty suffix. -/
def lookupLog {M : Type} (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler M)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (w : World) : NativeGoldRadixProgram.Outcome M → List Observation
  | .lookup reached _ => (run (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch reached.linear.memory) w).run.2
  | _ => []

private theorem after_linear_log {M : Type} (ctx : NativeGoldRadixProgram.Context) (bound : Bound) (a : NativeGoldRadixConstruction.Assembly)
    (rs : NativeGoldLinearWire.Relations) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (w : World) (status : NativeGoldLinearProgram.Outcome M) :
    let out := (run (NativeGoldRadixProgram.afterLinear ctx bound a rs single batch status) w).run
    out.2 = lookupLog ctx single batch w out.1 := by
  cases status <;> try rfl
  rename_i work result
  cases result with
  | stopped => rfl
  | done final =>
    simp only [NativeGoldRadixProgram.afterLinear]
    cases NativeGoldRadixConstruction.requests ctx.input.config with
    | none => rfl
    | some jobs =>
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,lookupLog]

/-- Split one actual radix invocation at the call to lookup. The price of
the prefix also holds when a later lookup encounters an exceptional stream. -/
theorem before_lookup_from_linear {M : Type} (ctx : NativeGoldRadixProgram.Context) (w : World)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M)
    (H V : ℕ)
    (binding : let start := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run
      start.2.length ≤ H ∧ observationWork start.2 ≤ V)
    (priced : ∀ bound a rs,
      (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run.1 = some bound →
      NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some a →
      NativeGoldRadixConstruction.relations ctx.input.config = some rs →
      let start := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run
      let linear := (run (NativeGoldLinearProgram.program (linearContext ctx a rs) single mem) w).run
      ¬Slow linear.2 w → start.2.length+linear.2.length ≤ H ∧ observationWork start.2+observationWork linear.2 ≤ V) :
    let full := (run (NativeGoldRadixProgram.program ctx single batch mem) w).run
    ∃ pre, full.2 = pre ++ lookupLog ctx single batch w full.1 ∧
      (¬Slow pre w → pre.length ≤ H ∧ observationWork pre ≤ V) := by
  let start := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run
  intro full
  dsimp only [full,NativeGoldRadixProgram.program]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases ready : start.1 with
  | none => exact ⟨start.2,rfl,fun _ => binding⟩
  | some bound =>
    simp only [NativeGoldRadixProgram.afterBinding]
    cases built : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots with
    | none => exact ⟨start.2,rfl,fun _ => binding⟩
    | some a =>
      dsimp only
      cases formed : NativeGoldRadixConstruction.relations ctx.input.config with
      | none => exact ⟨start.2,rfl,fun _ => binding⟩
      | some rs =>
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
        let linear := (run (NativeGoldLinearProgram.program (linearContext ctx a rs) single mem) w).run
        let tail := (run (NativeGoldRadixProgram.afterLinear ctx bound a rs single batch linear.1) w).run
        refine ⟨start.2++linear.2,?_,?_⟩
        · change start.2++(linear.2++tail.2) = (start.2++linear.2)++lookupLog ctx single batch w tail.1
          rw [List.append_assoc]; exact congrArg (fun l => start.2++(linear.2++l)) (after_linear_log ctx bound a rs single batch w linear.1)
        · intro safe
          rw [List.length_append,join]
          exact priced bound a rs ready built formed (safe_of_subset safe (List.subset_append_right ..))

theorem before_lookup {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : Bundle) (roles : Sources b ctx.input) (w : World)
    (profile : (parameters b .coefficients).queries.val = 544) (single : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (single p ws m) w).run.2 = []) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) :
    let full := (run (NativeGoldRadixProgram.program ctx single batch mem) w).run
    let B := linearProofBytes ctx.proof
    ∃ pre, full.2 = pre ++ lookupLog ctx single batch w full.1 ∧
      (¬Slow pre w → pre.length ≤ 5*B+585 ∧ observationWork pre ≤ 180000*(ctx.parent.input.length+B+216129)+5*B) := by
  let start := (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) w).run
  have paid := binding_cost b ctx.input roles ctx.parent w
  change start.2.length ≤ 11 ∧ observationWork start.2 ≤ 5643 at paid
  intro full B
  apply before_lookup_from_linear ctx w single batch mem
  · change start.2.length ≤ _ ∧ observationWork start.2 ≤ _; constructor <;> omega
  · intro bound a rs ready built formed _ linear safe
    have parent := (assembly_bounds b ctx.input roles ctx.parent w bound ready ctx.proof.borrowRoots a built).1
    have inputs := linear_inputs b ctx roles w bound ready a built rs formed
    have price := linear_cost _ b inputs w profile single quiet mem safe
    change linear.2.length ≤ 5*B+574 ∧ observationWork linear.2 ≤ 180000*(a.parent.input.length+B+214000)+5*B at price
    change start.2.length+linear.2.length ≤ _ ∧ observationWork start.2+observationWork linear.2 ≤ _
    constructor <;> omega

theorem lookup_parent {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : Bundle) (roles : Sources b ctx.input) (w : World)
    (profile : (parameters b .coefficients).queries.val = 544) (single : NativeGoldPcsProgram.Scheduler M)
    (quiet : ∀ p ws m w, (run (single p ws m) w).run.2 = []) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M)
    (reached : NativeGoldRadixProgram.Reached M) (lookup : NativeGoldLookupVerification.Outcome M)
    (ok : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached lookup) :
    reached.linear.parent.input.length ≤ ctx.parent.input.length+linearProofBytes ctx.proof+215646 := by
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ok
  have assembled := (assembly_bounds b ctx.input roles ctx.parent w reached.bound origin.1 ctx.proof.borrowRoots reached.assembly origin.2.1).1
  have inputs := linear_inputs b ctx roles w _ origin.1 _ origin.2.1 _ origin.2.2.1
  have growth := linear_growth _ b inputs w profile single quiet mem _ _ origin.2.2.2.1
  change reached.linear.parent.input.length ≤ reached.assembly.parent.input.length+linearProofBytes ctx.proof+213518 at growth
  omega

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
