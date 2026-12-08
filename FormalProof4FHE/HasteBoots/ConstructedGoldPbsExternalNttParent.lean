module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
open NativeTranscript (Transcript)
open NativeGoldPackedZeroWire (First Instance)
open NativeGoldSingleZeroVerifier (initial execute)
open NativeGoldRelationOpenings (Progress Item Call)
open NativeGoldPcsWire (Query)
open ConstructedGoldPbsExternalOpeningVolume (transcriptGrowth)
open ConstructedGoldPbsExternalZeroGrowth
open ConstructedGoldPbsExternalSetup (Roots Packet publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open NativeGoldPbsHadamardContext (Built Runtime construct)
open ConstructedGoldPbsHadamardContext (input)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem table_length (rows : First) (n width : ℕ) (count : rows.val.length = n)
    (columns : ∀ row ∈ rows.val, row.val.length = width) :
    (NativeGoldPackedZeroWire.firstCodec.encode rows).length ≤ 9+n*(9*(width+1)) := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode rows.val
    (9*(width+1)) (fun row h => by simpa only [columns row h] using CheckedPcsMetadataSize.row_length row)
  have header := NativeUsizeMessage.encode_length (⟨rows.val.length,rows.property⟩ : NativeUsizeMessage.Usize)
  rw [count,Nat.mul_comm] at body
  change (NativeUsizeMessage.encode ⟨rows.val.length,rows.property⟩ ++ rows.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add header body

set_option maxRecDepth 8192 in
/-- A completed calibrated zerocheck has passed both message-shape guards.
Thus a large unrelated payload cannot enlarge any of its message frames. -/
theorem finished_zero_growth (shape : NativeGoldPackedShape.Shape) (proof : Instance) (t : Transcript) (fuel : ℕ) (w : World)
    (fixed : NativeGoldPbsHadamardShape.build 19 4 16 = some shape) (claims : List NativeGoldPackedZeroVerifier.Subclaim)
    (finished : (execute shape proof fuel (initial t shape proof) w).1.inner.control = .finished claims) :
    (execute shape proof fuel (initial t shape proof) w).1.inner.state.transcript.input.length ≤ t.input.length+28215 := by
  obtain ⟨bound,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned t shape proof fuel w claims finished
  have first := (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1
  obtain ⟨d,deg,count,rows⟩ := NativeGoldPackedChecks.first_checked shape proof.first first
  obtain ⟨info,metadata,_,tailRows⟩ := NativeGoldSingleTailGuards.guards t shape proof fuel w claims finished
  have sizes : ((NativeGoldPbsHadamardShape.build 19 4 16).map (fun s => (s.numVariables.val,s.width.val))).getD (0,0) =
      (19,4) := by decide +kernel
  have degrees : (((NativeGoldPbsHadamardShape.build 19 4 16).bind NativeGoldPackedZeroPreflight.metadata).map
      (fun i => (i.degree,i.tailDegree))).getD (0,0) = (14,21) := by decide +kernel
  rw [fixed] at sizes
  rw [fixed,Option.bind_some,metadata] at degrees
  obtain ⟨vars,width⟩ := Prod.mk.inj (show (shape.numVariables.val,shape.width.val) = (19,4) from sizes)
  obtain ⟨d1,d2⟩ := Prod.mk.inj (show (info.degree,info.tailDegree) = (14,21) from degrees)
  have dAt := Option.some.inj (deg.symm.trans (NativeGoldPackedZeroPreflight.metadata_spec shape info metadata).1)
  have small := table_length proof.first 4 15 (count.trans width) (fun row h => by rw [(rows row h).1,dAt,d1])
  have price := hadamard_prices_of_sizes shape proof fixed 627 (by decide) (by omega) (fun row h => by
    have words := CheckedPcsMetadataSize.row_length row
    rw [tailRows row h,d2] at words
    omega)
  have cost := initialized_bound shape proof w t fuel 627 price
  have ranks := stage_le (shape.numVariables.val-1) (execute shape proof fuel (initial t shape proof) w).1
  have paid := cost.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 627 ranks) _)
  rw [vars] at paid
  omega

/-- The accepted-prefix transcript grows by the sum of the actual
opening frames. This also bounds the parent retained at a failed child. -/
theorem loop_growth {M : Type} (tables : NativeGoldBlockCode.Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler M) (workerFuel ix : ℕ) (items : List Item)
    (before : Progress M) (w : World) :
    let result := (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel ix items before) w).run.1
    let parent := match result with | .done p | .stopped p _ _ => p.parent
    parent.input.length ≤ before.parent.input.length+(items.map (transcriptGrowth query)).sum := by
  have trace := NativeGoldRelationOpenings.loop_trace tables query fieldFuel choose workerFuel ix items before w
  dsimp only
  generalize (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel ix items before) w).run.1 = result,
    (run (NativeGoldRelationOpenings.loop tables query fieldFuel choose workerFuel ix items before) w).run.2 = log at trace ⊢
  induction trace with
  | done => simp
  | stopped => exact Nat.le_add_right _ _
  | passed index item rest old after out ls result later ran advanced next ih =>
    obtain ⟨work,completion,parent,same,accepted,moved⟩ := NativeGoldRelationOpenings.advance_spec _ _ _ _ advanced
    have grew := ConstructedGoldPbsExternalOpeningVolume.accepted_single_growth
      ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel old.parent)
      choose workerFuel old.memory w work completion ((congrArg Prod.fst ran).trans same) parent accepted
    have size : after.parent.input.length ≤ old.parent.input.length+transcriptGrowth query item := by
      rw [moved]
      simpa only [Call.context,transcriptGrowth,ConstructedGoldPbsExternalOpeningVolume.claimSize,
        ConstructedGoldPbsExternalOpeningVolume.openingSize,Nat.add_assoc] using grew
    simp only [List.map_cons,List.sum_cons]
    exact ih.trans ((Nat.add_le_add_right size _).trans_eq (Nat.add_assoc ..))

/-- Packet bound on the parent forwarded by a successful native-modeled
Hadamard relation, including all 33 authenticated source openings. -/
theorem completed_relation_parent {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (roots : Roots)
    (p : Packet Unit) (w : World) (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start (NativeGoldPbsParameters.retained bundle) (publicSetup roots)
      p.statement p.proof.payload.sources (NativeGoldProfileParent.parent
        (NativeGoldProfileConstruction.description bundle.specification) roots.id)) w).run.1 = some binding)
    (runtime : Runtime) (attached : runtime.parent = binding.parent) (payload : runtime.proof = p.proof.payload.hadamard)
    (built : Built) (ok : construct (input bundle 8 1 p.proof.payload.sources.evaluations (publicSetup roots).br.roots) runtime = some built)
    (choose : NativeGoldPcsProgram.Scheduler M) (mem : M) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (verification : (run (NativeGoldRelationVerification.program built.context choose mem) w).run.1 =
      .verification prior.prepared prior.machine prior.claim prior.query prior.terminal (.done prior.progress)) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters bundle .coefficients).queries.val
    prior.progress.parent.input.length ≤ 2*b+40054+33*(6865+8*q) := by
  intro b q
  let ctx := built.context
  obtain ⟨t,ready,machine,finished,terminal,converted,opened⟩ :=
    NativeGoldRelationVerification.program_origin _ _ _ _ _ _ _ _ _ _ verification
  have origin := NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ w t prior.prepared ready
  have tAt := origin.2.2.2.2
  subst t
  have received := ConstructedGoldPbsExternalHadamardCost.first_challenge_parent_bytes bundle roots p w binding bound
    runtime attached built ok prior.prepared.parent prior.prepared ready
  have fixed := ConstructedGoldPbsExternalHadamardCost.fixed_shape _ _ _ _ _ _ ok
  obtain ⟨vars,width⟩ := ConstructedGoldPbsHadamardContext.geometry _ _ _ _ _ _ _ ok
  rw [machine] at finished
  have zero := finished_zero_growth ctx.shape ctx.proof.zero prior.prepared.parent ctx.zeroFuel w fixed.2 [prior.claim] finished
  rw [←machine] at zero
  have checked := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp origin.1
  have valueCount := checked.2.2.2.1.trans checked.2.2.1.symm
  have values := table_length ctx.proof.values 33 4 (valueCount.trans fixed.1)
    (fun r h => (checked.2.2.2.2.2 r h).trans width)
  have termAt := (NativeGoldRelationTerminal.terminal_spec _ _ _ _ _ terminal).2
  have terminalBytes : prior.terminal.input.length ≤ b+40054 := by
    rw [termAt,NativeGoldRelationTerminal.bindValues,frame_size]
    have : (NativeTranscript.utf8 "packed relation terminal values").length = 31 := by decide +kernel
    change (NativeGoldPackedZeroWire.firstCodec.encode built.context.proof.values).length ≤ _ at values
    change prior.prepared.parent.input.length ≤ b+10297 at received
    omega
  obtain ⟨geometry,first,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid _ _ _ _ _ _ finished
  have dims := contract.dimensions prior.claim List.mem_cons_self
  have shapeAt : geometry.first = ctx.shape := Option.some.inj geometry.head.symm
  have models := NativeGoldPcsWire.fromPairs_spec _ _ converted
  have qsize := CheckedPcsMetadataSize.query_length prior.query ctx.shape.width.val (by rw [width])
    (fun pair h => by
      have present : NativeGoldPcsWire.pairModel pair ∈ prior.query.models := List.mem_map_of_mem h
      rw [models,dims.1] at present
      exact valid _ present)
  have ct : prior.query.val.length = 19 := calc
    _ = prior.query.models.length := (List.length_map ..).symm
    _ = prior.claim.query.length := congrArg List.length models
    _ = geometry.first.numVariables.val := dims.2.1
    _ = ctx.shape.numVariables.val := congrArg (fun s : NativeGoldPackedShape.Shape => s.numVariables.val) shapeAt
    _ = 19 := vars
  rw [ct] at qsize
  have lim := (ConstructedGoldPbsExternalOpeningVolume.hadamard_item_limits bundle p _ runtime built ok payload prior.query).2.2
  have grew := loop_growth ctx.tables prior.query ctx.fieldFuel choose ctx.workerFuel 0 (NativeGoldRelationVerification.items ctx)
    ⟨prior.terminal,mem,[]⟩ w
  dsimp only at grew
  rw [opened] at grew
  change prior.progress.parent.input.length ≤ prior.terminal.input.length+_ at grew
  change ((NativeGoldRelationVerification.items ctx).map (transcriptGrowth prior.query)).sum ≤ 33*((NativeGoldPcsWire.queryCodec.encode prior.query).length+8*q+700)+b at lim
  omega

/-- The first transform child inherits this particular progress parent from
the ordinary outer verifier, for any scheduler, assignment of oracle bytes
or driver fuel. The roots and payload are those installed by the byte entry. -/
theorem handoff_parent {M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof M)
    (roots : Roots) (p : Packet Unit) (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching).inner =
      publicSetup roots) (id : ctx.id = roots.id) (statement : ctx.statement = p.statement) (payload : ctx.proof = p.proof)
    (handoff : ConstructedGoldClassicalNttEntry.handoff (run (ConstructedGoldClassicalNttEntry.prefixProgram ctx mem) w).run.1 =
      some prior) :
    let b := (requestCodec.encode p).length
    let q := (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val
    prior.progress.parent.input.length ≤ 2*b+40054+33*(6865+8*q) := by
  have outer := ConstructedGoldClassicalNttEntry.handoff_spec _ _ handoff
  have profile := ConstructedGoldClassicalPbsEntry.program_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ outer
  have actual := NativeGoldClassicalPbsEntry.program_origin _ _ _ _ _ _ _ _ _ _ _ _ profile.2
  have received := (NativeGoldProfileParent.start_origin _ w _ actual.2.2.2.1).2
  have contextId : ctx.id = InputIndexedOracle.sha512 w (NativeGoldProfileParent.idInput prior.profile) := actual.2.1
  rw [←contextId,id,(NativeGoldProfileConstruction.build_spec _ _ profile.1).1] at received
  have inner := actual.2.2.2.2.2.2.2
  change (run (NativeGoldPbsHadamardEntry.program (NativeGoldPbsParameters.retained ctx.bundle)
    (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching).inner
    ctx.statement ctx.proof.payload (NativeGoldClassicalPbsEntry.execution ctx.runtime prior.parent) ctx.single mem) w).run.1 = _ at inner
  rw [setup,statement,payload] at inner
  obtain ⟨bound,⟨length,digits,dec,_,_,formed⟩,_,verified⟩ := NativeGoldPbsHadamardEntry.program_origin _ _ _ _ _ _ _ _ _ _ _ _ inner
  have geometry : NativeGoldPbsValidation.decomposition (publicSetup roots).config = some (2097152,8) := by
    change NativeGoldPbsValidation.decomposition (ConstructedGoldPbsHadamardEntry.config 1 1) = _
    decide +kernel
  have lengthAt := (Prod.mk.inj (Option.some.inj (dec.symm.trans geometry))).1
  subst length
  let rt := NativeGoldPbsHadamardEntry.runtime (NativeGoldClassicalPbsEntry.execution ctx.runtime prior.parent)
    prior.binding p.proof.payload
  change construct (input ctx.bundle 8 1 p.proof.payload.sources.evaluations (publicSetup roots).br.roots) rt = some prior.built at formed
  change (run (NativeGoldPbsInnerBinding.start _ _ _ _ prior.parent) w).run.1 = _ at bound
  rw [received] at bound
  exact completed_relation_parent ctx.bundle roots p w prior.binding bound rt rfl rfl prior.built formed ctx.single mem prior verified

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
