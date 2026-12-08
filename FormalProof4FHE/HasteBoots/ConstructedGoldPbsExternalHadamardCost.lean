module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPublicBudget
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldPbsParameters (contextInput context_exact)
open NativeGoldPbsHadamardContext (Runtime Built construct)
open ConstructedGoldPbsHadamardContext (input)
open ConstructedGoldPbsExternalVerifier (observationWork)
open NativeGoldRelationPreflight (begin Prepared)
open OracleProgram (run)
open InputIndexedOracle (World)
noncomputable section

private theorem context_cost (sources : List (Oracle Stored)) (w : World)
    (small : ∀ s ∈ sources, (contextInput s.parameters).length ≤ 512) :
    let result := (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources) w).run
    result.2.length = sources.length ∧ observationWork result.2 ≤ 513*sources.length := by
  induction sources with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons head tail ih =>
    obtain ⟨count,cost⟩ := ih (fun s h => small s (List.mem_cons_of_mem _ h))
    have headSize := small head List.mem_cons_self
    simp only [NativeSharedLookupParent.contexts,OracleProgram.run_bind,ObservationReplay.run_bind,context_exact,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.singleton_append,List.length_cons,count]
    refine ⟨True.intro,?_⟩
    unfold observationWork at cost ⊢
    simp only [List.length_cons,count,Nat.mul_add,Nat.mul_one]
    change tail.length + 1 + ((contextInput head.parameters).length + ClosedByteMachineRootBudget.inputWork
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row tail) w).run.2) ≤ _
    rw [count] at cost
    omega

/-- The two shape checks can return before hashing. If both pass, context
lookup makes one observation per source, including repeated parameters. -/
theorem relation_preflight_cost (ctx : NativeGoldRelationVerification.Context) (w : World)
    (small : ∀ s ∈ ctx.sources.val, (contextInput s.parameters).length ≤ 512) :
    let result := (run (begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
      ctx.proof.values ctx.proof.openings.val.length) w).run
    result.2.length ≤ ctx.sources.val.length ∧ observationWork result.2 ≤ 513*ctx.sources.val.length := by
  have cost := context_cost ctx.sources.val w small
  unfold begin
  split
  · split
    · simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      cases (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) w).run.1 with
      | none => exact ⟨(List.append_nil _ ▸ cost.1.le),(List.append_nil _ ▸ cost.2)⟩
      | some keys =>
        dsimp only
        split <;> simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] <;> exact ⟨cost.1.le,cost.2⟩
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

private theorem fixed_shape (b : Bundle) (r : NativeUsizeMessage.Usize) (ev key : Vector Digest)
    (runtime : Runtime) (built : Built) (ok : construct (input b 8 r ev key) runtime = some built) :
    built.context.sources.val.length = 33 ∧
    NativeGoldPbsHadamardShape.build 19 4 16 = some built.context.shape := by
  have digits := ConstructedGoldPbsHadamardContext.digits_eight b r ev key runtime built ok
  have facts := NativeGoldPbsHadamardContext.counts _ runtime built ok
  have builtShape := (NativeGoldPbsHadamardContext.construct_spec _ runtime built ok).2.2.1
  have vars : (parameters b .evaluations).numVariables = 19 :=
    Fin.ext (ClassicalGoldRoleBundle.stage_geometry b .evaluations).1
  have width : (parameters b .coefficients).width = 4 :=
    Fin.ext (ClassicalGoldRoleBundle.stage_geometry b .coefficients).2.1
  have pairs : built.pairs = 16 := Fin.ext (by change built.pairs.val = 16; omega)
  change NativeGoldPbsHadamardShape.build (parameters b .evaluations).numVariables (parameters b .coefficients).width _ = _ at builtShape
  rw [vars,width,pairs] at builtShape
  exact ⟨by omega,builtShape⟩

theorem hadamard_preflight_cost (b : Bundle) (r : NativeUsizeMessage.Usize) (ev key : Vector Digest)
    (runtime : Runtime) (built : Built) (ok : construct (input b 8 r ev key) runtime = some built) (w : World) :
    let ctx := built.context
    let result := (run (begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
      ctx.proof.values ctx.proof.openings.val.length) w).run
    result.2.length ≤ 33 ∧ observationWork result.2 ≤ 16929 := by
  have count := (fixed_shape b r ev key runtime built ok).1
  have cost := relation_preflight_cost built.context w (by
    intro s h
    rw [ConstructedGoldPbsHadamardContext.retained_sources b 8 r ev key runtime built ok s h]
    exact ConstructedGoldPbsSetupInputLengths.context_bytes b .evaluations)
  rw [count] at cost
  exact cost

private theorem digest_bytes (v : Vector Digest) (n : v.val.length = 33) :
    (NativeGoldRelationPreflight.digestVector.encode v).length = 2113 := by
  change (NativeGoldPbsSetupWire.rootsCodec.encode v).length = _
  rw [ConstructedGoldPbsExternalPacketCodec.roots_encode_length]
  have header : (⟨v.val.length,v.property⟩ : NativeUsizeMessage.Usize) = 33 := Fin.ext n
  rw [header,n]
  decide +kernel

/-- At the first relation, the next challenge transcript inherits exactly
one calibrated shape and two ordered vectors of 33 SHA-512 digests. -/
theorem hadamard_preflight_growth (b : Bundle) (r : NativeUsizeMessage.Usize) (ev key : Vector Digest)
    (runtime : Runtime) (built : Built) (ok : construct (input b 8 r ev key) runtime = some built) (w : World)
    (after : NativeTranscript.Transcript) (prepared : Prepared)
    (ready : (run (begin NativeGoldBlockCode.description.row built.context.parent built.context.shape built.context.sources
      built.context.proof.values built.context.proof.openings.val.length) w).run.1 = (after,some prepared)) :
    after.input.length = runtime.parent.input.length + 4361 := by
  obtain ⟨count,shape⟩ := fixed_shape b r ev key runtime built ok
  have sized : ((NativeGoldPbsHadamardShape.build 19 4 16).map
      (fun s => (NativeGoldPackedShape.shapeCodec.encode s).length)).getD 0 = 79 := by decide +kernel
  rw [shape] at sized
  have origin := NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ w after prepared ready
  have keys := NativeSharedLookupParent.contexts_length _ _ w _ origin.2.2.1
  rw [count] at keys
  have contextsSize := digest_bytes (NativeGoldRelationPreflight.contexts prepared.keys)
    (by simpa only [NativeGoldRelationPreflight.contexts,List.length_map] using keys)
  have rootsSize := digest_bytes (NativeGoldRelationPreflight.roots prepared.keys)
    (by simpa only [NativeGoldRelationPreflight.roots,List.length_map] using keys)
  have parentAt := (NativeGoldPbsHadamardContext.construct_spec _ runtime built ok).2.2.2.2.2.1
  rw [origin.2.2.2.2,origin.2.2.2.1,NativeGoldRelationPreflight.bindSources_input,List.length_append,TranscriptFrame.encode_length,parentAt]
  simp only [NativeGoldRelationPreflight.payload,List.length_append,contextsSize,rootsSize]
  have labelSize : (NativeTranscript.utf8 "HasteBoots canonical packed relation v2").length = 39 := by decide +kernel
  change (NativeGoldPackedShape.shapeCodec.encode built.context.shape).length = 79 at sized
  omega

private theorem profile_parent_length (b : Bundle) (digest : Digest) :
    let profile := NativeGoldProfileConstruction.description b.specification
    (NativeGoldProfileParent.parent profile digest).input.length ≤ 2636 := by
  intro profile
  change (NativeTranscript.appendBytes (NativeGoldProfileParent.atomicColumns (NativeGoldProfileParent.typedPrime digest))
    (NativeTranscript.utf8 "classical trusted profile") (NativeGoldProfileWire.profileCodec.encode profile)).input.length ≤ _
  have encoded := NativeGoldProfileFrames.description_length b.specification
  change (NativeGoldProfileWire.profileCodec.encode profile).length ≤ 2048 at encoded
  have bytes : (NativeTranscript.appendBytes (NativeGoldProfileParent.atomicColumns (NativeGoldProfileParent.typedPrime digest))
      (NativeTranscript.utf8 "classical trusted profile") (NativeGoldProfileWire.profileCodec.encode profile)).input.length =
      588 + (NativeGoldProfileWire.profileCodec.encode profile).length := by
    simp only [NativeGoldProfileParent.atomicColumns,NativeGoldProfileParent.atomicZero,NativeGoldProfileParent.atomicPhases,
      NativeGoldProfileParent.atomicNtt,NativeGoldProfileParent.typedPrime,NativeTranscript.appendBytes,NativeTranscript.new,
      NativeTranscript.absorb,List.length_append,TranscriptFrame.encode_length,TranscriptFrame.littleEndian_length,
      List.length_ofFn,List.length_nil]
    simp only [←Nat.add_assoc]
    congr 1
  omega

/-- The transcript entering Hadamard zerocheck is paid for by the request
once, plus the fixed profile, setup, source keys and relation framing. -/
theorem first_challenge_parent_bytes (b : Bundle) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (p : ConstructedGoldPbsExternalSetup.Packet Unit) (w : World)
    (binding : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start (NativeGoldPbsParameters.retained b)
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload.sources
      (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description b.specification) roots.id)) w).run.1 = some binding)
    (runtime : Runtime) (attached : runtime.parent = binding.parent) (built : Built)
    (ok : construct (input b 8 1 p.proof.payload.sources.evaluations
      (ConstructedGoldPbsExternalSetup.publicSetup roots).br.roots) runtime = some built)
    (after : NativeTranscript.Transcript) (prepared : Prepared)
    (ready : (run (begin NativeGoldBlockCode.description.row built.context.parent built.context.shape built.context.sources
      built.context.proof.values built.context.proof.openings.val.length) w).run.1 = (after,some prepared)) :
    after.input.length ≤ (ConstructedGoldPbsExternalPacketCodec.requestCodec.encode p).length + 10297 := by
  have start := profile_parent_length b roots.id
  have bindingSize := ConstructedGoldPbsExternalPacketCodec.inner_binding_growth p roots _ w _ binding bound
  have growth := hadamard_preflight_growth b 1 _ _ runtime built ok w after prepared ready
  rw [attached] at growth
  omega

/-- The initial tick either rejects before a challenge or opens a 72-element
equality vector. The first hash key contains the checked relation transcript. -/
theorem first_tick (b : Bundle) (r : NativeUsizeMessage.Usize) (ev key : Vector Digest)
    (runtime : Runtime) (built : Built) (ok : construct (input b 8 r ev key) runtime = some built)
    (parent : NativeTranscript.Transcript) (w : World) :
    let ctx := built.context
    let initial := NativeGoldSingleZeroVerifier.initial parent ctx.shape ctx.proof.zero
    let log := (run (NativeGoldSingleZeroVerifier.tick ctx.shape ctx.proof.zero initial) w).run.2
    let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus (NativeGoldSingleZeroWire.bindShape parent ctx.shape)
      .vector NativeGoldPackedZeroVerifier.equalityLabel 72
    log = [] ∨ log = [.start phase.pending.input] ∧ phase.pending.input.length = parent.input.length + 276 := by
  intro ctx initial log phase
  obtain ⟨vars,width⟩ := ConstructedGoldPbsHadamardContext.geometry b 8 r ev key runtime built ok
  have shape := (fixed_shape b r ev key runtime built ok).2
  have sized : ((NativeGoldPbsHadamardShape.build 19 4 16).map
      (fun s => (NativeGoldPackedShape.shapeCodec.encode s).length)).getD 0 = 79 := by decide +kernel
  rw [shape] at sized
  change (NativeGoldPackedShape.shapeCodec.encode ctx.shape).length = 79 at sized
  have count : ctx.shape.width.val*(ctx.shape.numVariables.val-1) = 72 := by
    change built.context.shape.width.val * (built.context.shape.numVariables.val-1) = 72
    rw [width,vars]
  have fits : ctx.shape.width.val*(ctx.shape.numVariables.val-1) < 2^64 := by rw [count]; decide
  simp only [log,initial,NativeGoldSingleZeroVerifier.run_tick,NativeGoldSingleZeroVerifier.initial,NativeGoldSingleZeroWire.begin]
  cases NativeGoldPackedZeroPreflight.metadata ctx.shape with
  | none => exact Or.inl rfl
  | some info =>
    cases checked : NativeGoldPackedChecks.checkFirst ctx.shape ctx.proof.zero.first with
    | false => exact Or.inl rfl
    | true =>
      right
      constructor
      · have sameCount : (⟨_,fits⟩ : NativeUsizeMessage.Usize) = 72 := Fin.ext count
        simp only [ite_true,NativeGoldSingleZeroVerifier.tickExecute,NativeGoldSingleZeroVerifier.prepare,
          dite_eq_left fits,sameCount]
        rfl
      · simp only [phase,NativePrimeRequest.phase,NativePrimeRequest.prepare,TypedFieldRequest.prepare,
          TypedFieldRequest.kindBytes,NativeTranscript.beginField,NativeGoldSingleZeroWire.bindShape,NativeTranscript.appendBytes,
          NativeTranscript.absorb,WriterT.run_mk,List.length_append,TranscriptFrame.encode_length,TranscriptFrame.littleEndian_length,
          NativeGoldPackedZeroVerifier.equalityLabel,sized,Nat.add_assoc]
        congr 1

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardCost
