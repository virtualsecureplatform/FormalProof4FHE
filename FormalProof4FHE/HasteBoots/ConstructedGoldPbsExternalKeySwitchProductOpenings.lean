module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductZeroCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningVolume
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttParent
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings
open ConstructedGoldPbsExternalKeySwitchProductZeroCost (calibratedProductShape product_shape finished_growth)
open ConstructedGoldPbsExternalKeySwitchBindingCost (Inputs)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningVolume (openingSize transcriptGrowth)
open NativeGoldRelationVerification (Context)
open NativeGoldRelationPreflight (initialCheck begin Prepared)
open NativeGoldRelationOpenings (Progress Item)
open NativeGoldSingleZeroVerifier (initial execute)
open NativeTranscript (Transcript)
open ClassicalGoldRoleBundle (Bundle parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def openingBytes (proof : NativeGoldRelationVerification.Proof) :=
  (proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
  (proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length

/-- Evaluation roots and public key roots both use the original final-role parameters. -/
theorem source_roles {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : Bundle) (i : Inputs b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (mem : M) (w : World) (prep : NativeGoldKeySwitchPrefix.Prepared M)
    (ready : (run (ConstructedGoldPbsExternalKeySwitchGate.program ctx single mem) w).run.1 = .ready prep)
    (ntt : NativeGoldPbsNttLoop.Progress M) (rel : Context) (built : NativeGoldKeySwitchPrefix.productContext ctx prep ntt = some rel) :
    ∀ source ∈ rel.sources.val, source.parameters = parameters b .finalInput := by
  have src := (NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ built).2.1
  have publicKey := (NativeGoldPbsParameters.public_origin _ _ _ w prep.keys
    (ConstructedGoldPbsExternalKeySwitchNttCost.ready_links ctx single mem w prep ready).1).2
  have ev (source) (member : source ∈ (NativeGoldKeySwitchWire.evaluations ctx.input).val) : source.parameters = parameters b .finalInput := by
    obtain ⟨_,_,eq⟩ := List.mem_map.mp member
    cases eq; exact i.roles 1
  intro source member
  rw [NativeGoldNttRelationData.vector_spec _ _ src] at member
  rcases List.mem_append.mp member with pair | last
  · obtain ⟨pair,hit,selected⟩ := List.mem_flatMap.mp pair
    have both := List.of_mem_zip hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with same | same
    · subst source; exact ev _ (List.mem_of_mem_take both.1)
    · subst source
      have key := both.2
      rw [publicKey] at key
      obtain ⟨_,_,eq⟩ := List.mem_map.mp key
      rw [←eq]; exact i.roles 2
  · exact ev _ (List.mem_of_mem_drop (List.mem_of_mem_take last))

abbrev preflight (rel : Context) := begin NativeGoldBlockCode.description.row rel.parent rel.shape rel.sources
  rel.proof.values rel.proof.openings.val.length

theorem preflight_cost (rel : Context) (b : Bundle) (w : World) (shape : rel.shape = calibratedProductShape)
    (roles : ∀ source ∈ rel.sources.val, source.parameters = parameters b .finalInput) :
    let log := (run (preflight rel) w).run.2
    log.length ≤ 27 ∧ observationWork log ≤ 13851 := by
  by_cases ok : initialCheck rel.shape rel.sources rel.proof.values rel.proof.openings.val.length = true
  · have count := ((NativeGoldRelationPreflight.initialCheck_iff ..).mp ok).2.2.1
    rw [shape] at count
    change rel.sources.val.length = 27 at count
    have priced := ConstructedGoldPbsExternalHadamardCost.relation_preflight_cost rel w (by
      intro source member; rw [roles _ member]; exact ConstructedGoldPbsSetupInputLengths.context_bytes b .finalInput)
    dsimp only at priced
    rw [count] at priced
    exact priced
  · simp only [preflight,begin,ok]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem digest_bytes (v : NativePrefixCodec.Vector NativeRootMessage.Digest) (count : v.val.length = 27) :
    (NativeGoldRelationPreflight.digestVector.encode v).length = 1729 := by
  change (NativeGoldPbsSetupWire.rootsCodec.encode v).length = _
  rw [ConstructedGoldPbsExternalPacketCodec.roots_encode_length]
  have header : (⟨v.val.length,v.property⟩ : NativeUsizeMessage.Usize) = 27 := Fin.ext count
  rw [header,count]; decide +kernel

theorem preflight_growth (rel : Context) (w : World) (shape : rel.shape = calibratedProductShape)
    (previous : Transcript) (p : Prepared) (begun : (run (preflight rel) w).run.1 = (previous,some p)) :
    p.parent.input.length = rel.parent.input.length+3581 := by
  have orig := NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ _ _ _ begun
  have count := ((NativeGoldRelationPreflight.initialCheck_iff ..).mp orig.1).2.2.1
  have keys := NativeSharedLookupParent.contexts_length _ _ w _ orig.2.2.1
  rw [count,shape] at keys
  change p.keys.val.length = 27 at keys
  have contexts := digest_bytes (NativeGoldRelationPreflight.contexts p.keys)
    (by simpa only [NativeGoldRelationPreflight.contexts,List.length_map] using keys)
  have roots := digest_bytes (NativeGoldRelationPreflight.roots p.keys)
    (by simpa only [NativeGoldRelationPreflight.roots,List.length_map] using keys)
  have sized : (NativeGoldPackedShape.shapeCodec.encode calibratedProductShape).length = 67 := by decide +kernel
  have label : (NativeTranscript.utf8 "HasteBoots canonical packed relation v2").length = 39 := by decide +kernel
  rw [orig.2.2.2.1,NativeGoldRelationPreflight.bindSources_input,List.length_append,TranscriptFrame.encode_length]
  simp only [NativeGoldRelationPreflight.payload,shape,List.length_append,contexts,roots,sized,label]

/-- Cost of every original single-source PCS opening, including a stop partway through the list.
The returned nine-coordinate query is shared by all 27 openings. -/
theorem opening_cost {M : Type} (rel : Context) (b : Bundle) (w : World) (shape : rel.shape = calibratedProductShape)
    (roles : ∀ source ∈ rel.sources.val, source.parameters = parameters b .finalInput)
    (quota : (parameters b .finalInput).queries.val = 544)
    (single : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) (mem : M)
    (previous : Transcript) (prepared : Prepared) (begun : (run (preflight rel) w).run.1 = (previous,some prepared))
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (finished : (execute rel.shape rel.proof.zero rel.zeroFuel (initial prepared.parent rel.shape rel.proof.zero) w).1.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal
      (execute rel.shape rel.proof.zero rel.zeroFuel (initial prepared.parent rel.shape rel.proof.zero) w).1.inner.state.transcript
      rel.shape claim rel.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query) :
    let items := NativeGoldRelationVerification.items rel
    let B := openingBytes rel.proof
    let limit := rel.parent.input.length+B+235907
    let out := (run (NativeGoldRelationOpenings.loop rel.tables query rel.fieldFuel single rel.workerFuel 0 items ⟨parent,mem,[]⟩) w).run
    (match out.1 with | .done p | .stopped p _ _ => p.parent).input.length ≤ limit ∧
      (¬Slow out.2 w → out.2.length ≤ 5*B+378 ∧ observationWork out.2 ≤ 265788*limit+5*B) := by
  intro items B limit out
  have orig := NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ _ _ _ begun
  have checked := (NativeGoldRelationPreflight.initialCheck_iff ..).mp orig.1
  have count : rel.shape.numFactors.val = 27 := shape ▸ rfl
  have width : rel.shape.width.val = 4 := shape ▸ rfl
  have vars : rel.shape.numVariables.val = 9 := shape ▸ rfl
  have values := ConstructedGoldPbsExternalNttParent.table_length rel.proof.values 27 4 (checked.2.2.2.1.trans count)
    (fun row hit => (checked.2.2.2.2.2 row hit).trans width)
  have first := preflight_growth rel w shape previous prepared begun
  have paid := finished_growth rel.proof.zero prepared.parent w rel.zeroFuel [claim] (shape ▸ finished)
  rw [←shape] at paid
  have termAt := (NativeGoldRelationTerminal.terminal_spec _ _ _ _ _ terminal).2
  have start : parent.input.length ≤ rel.parent.input.length+20528 := by
    rw [termAt,NativeGoldRelationTerminal.bindValues,ConstructedGoldPbsExternalZeroGrowth.frame_size]
    have label : (NativeTranscript.utf8 "packed relation terminal values").length = 31 := by decide +kernel
    omega
  obtain ⟨geom,firstAt,contract,valid⟩ := NativeGoldSingleZeroReturned.query_valid _ _ _ _ _ _ finished
  have dims := contract.dimensions claim List.mem_cons_self
  have geomAt : geom.first = rel.shape := Option.some.inj geom.head.symm
  have models := NativeGoldPcsWire.fromPairs_spec _ _ converted
  have queryBytes := CheckedPcsMetadataSize.query_length query rel.shape.width.val width.le (fun pair hit => by
    have present : NativeGoldPcsWire.pairModel pair ∈ query.models := List.mem_map_of_mem hit
    rw [models,dims.1] at present
    exact valid _ present)
  have arity : query.val.length = 9 := calc
    _ = query.models.length := (List.length_map ..).symm
    _ = claim.query.length := congrArg List.length models
    _ = geom.first.numVariables.val := dims.2.1
    _ = _ := (congrArg (fun s : NativeGoldPackedShape.Shape => s.numVariables.val) geomAt).trans vars
  rw [arity] at queryBytes
  have size : items.length ≤ 27 := by
    simp only [items,NativeGoldRelationVerification.items,List.length_zip,checked.2.2.2.2.1,count,Nat.min_le_right]
  have itemRole (it : Item) (member : it ∈ items) := roles _ (List.of_mem_zip (List.of_mem_zip member).1).1
  have packet := ConstructedGoldPbsExternalOpeningVolume.wire_sum rel.sources.val rel.proof.values.val rel.proof.openings.val
  change (items.map (fun it => (NativeLookupRequestWire.rowCodec.encode it.1.2).length+openingSize it)).sum ≤ B at packet
  have less (ls : List Item) : (ls.map openingSize).sum ≤
      (ls.map (fun it => (NativeLookupRequestWire.rowCodec.encode it.1.2).length+openingSize it)).sum := by
    induction ls with
    | nil => rfl
    | cons it ls ih => exact Nat.add_le_add (Nat.le_add_left _ _) ih
  have bytes := (less items).trans packet
  have quotas := ConstructedGoldPbsExternalOpeningVolume.growth_sum query items 544 (fun it h =>
    (congrArg (fun p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => p.queries.val) (itemRole it h)).trans quota)
  have copies := Nat.mul_le_mul_right ((NativeGoldPcsWire.queryCodec.encode query).length+8*544+700) size
  have growth : parent.input.length+(items.map (transcriptGrowth query)).sum ≤ limit := by
    rw [quotas]; change _ ≤ rel.parent.input.length+B+235907; omega
  let before : Progress M := ⟨parent,mem,[]⟩
  have moved := ConstructedGoldPbsExternalNttParent.loop_growth rel.tables query rel.fieldFuel single rel.workerFuel 0 items before w
  refine ⟨moved.trans growth,?_⟩
  intro safe
  have h := ConstructedGoldPbsExternalOpeningCost.relation_opening_count rel.tables query rel.fieldFuel single quiet rel.workerFuel
    0 items before w (fun it hit => by rw [itemRole it hit]; exact (ClassicalGoldRoleBundle.stage_geometry b .finalInput).2.1.le) safe
  have v := ConstructedGoldPbsExternalOpeningVolume.relation_opening_volume b rel.tables query rel.fieldFuel single quiet rel.workerFuel
    0 items before w (fun it hit => ⟨.finalInput,itemRole it hit⟩) safe
  change out.2.length ≤ 5*(items.map openingSize).sum+14*items.length at h
  change observationWork out.2 ≤ items.length*(9844*(parent.input.length+_))+5*_ at v
  have vol := Nat.mul_le_mul size (Nat.mul_le_mul_left 9844 growth)
  exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductOpenings
