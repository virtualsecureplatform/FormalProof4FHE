module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupForkCost
public import FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
import all FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds
import all FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeSharedLookupPrelude (Ready protocol protocol_contract)
open NativeScalarBatchWire (Statement RoundPacket Info)
open NativeExtensionFields (goldilocksBasis Goldilocks3)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open ConstructedGoldPbsExternalVerifier (observationWork)
open OracleProgram (run)
noncomputable section

private theorem short_statement (s : Statement) (limit : ℕ) (counts : s.infos.val.length ≤ limit ∧ s.claims.val.length ≤ limit) :
    (NativeScalarBatchWire.statementCodec.encode s).length ≤ 18+46*limit := by
  have infos := CheckedPcsMetadataSize.flatMap_length_le NativeScalarBatchWire.infoCodec.encode s.infos.val 18 (by
    intro info _
    rw [NativeScalarBatchWire.info_encode,List.length_append]
    exact Nat.add_le_add (NativeUsizeMessage.encode_length _) (NativeUsizeMessage.encode_length _))
  have claims := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension s.claims.val 28
    (fun value _ => CheckedScalarStatementSize.gold_length value)
  have h₁ := NativeUsizeMessage.encode_length (⟨_,s.infos.property⟩ : NativeUsizeMessage.Usize)
  have h₂ := NativeUsizeMessage.encode_length (⟨_,s.claims.property⟩ : NativeUsizeMessage.Usize)
  change (NativePrefixCodec.usize.encode _).length ≤ 9 at h₁ h₂
  rw [NativeScalarBatchWire.statement_encode]
  simp only [List.length_append]
  omega

private theorem short_round (s : Statement) (p : NativeScalarBatchPreflight.Proof)
    (limit : ℕ) (count : s.infos.val.length ≤ limit) (degrees : ∀ i ∈ s.infos.val, i.maxMultiplicands.val ≤ 4)
    (shape : NativeScalarBatchPreflight.proofShape s p = true) (round : NativeUsizeMessage.Usize) (packet : RoundPacket)
    (prepared : NativeScalarBatchRoundPacket.packet round p = some packet) :
    (NativeScalarBatchWire.roundCodec.encode packet).length ≤ 18+149*limit := by
  obtain ⟨messages,collected,rest⟩ := Option.bind_eq_some_iff.mp prepared
  split at rest
  · cases Option.some.inj rest
    have paired := NativeScalarCheckedFrameBounds.collected_shapes _ _ _ _
      ((NativeScalarBatchPreflight.proofShape_iff _ _).mp shape) collected
    have n := paired.length_eq.symm.le.trans count
    have widths := NativeScalarCheckedFrameBounds.paired_widths paired degrees
    have body := CheckedPcsMetadataSize.flatMap_length_le NativeScalarBatchWire.messageCodec.encode messages 149
      (fun message member => NativeScalarCheckedFrameBounds.message_size message (widths message member))
    have index := NativeUsizeMessage.encode_length round
    have h := NativeUsizeMessage.encode_length (⟨messages.length,‹messages.length < 2^64›⟩ : NativeUsizeMessage.Usize)
    change (NativePrefixCodec.usize.encode _).length ≤ 9 at h
    rw [NativeScalarBatchWire.round_encode]
    simp only [List.length_append]
    omega
  · cases rest

/-- The compiled equality statement itself supplies the number and degrees of
the scalar claims. Only checked proof packets enter the round transcript. -/
theorem collector_scalar_budget {count : ℕ} (fits : count ≤ 2^64)
    (requests : Fin count → NativeSharedLookupStatement.Request) (n : NativeUsizeMessage.Usize)
    (multiplicities : List (List NativeFieldRepresentation.GoldWord)) (roots : List NativeRootMessage.Digest)
    (rootFits : roots.length < 2^64) (f g t : ℕ) (child : Transcript) (w : World) (ready : Ready n.val)
    (maxRoots base tick : ℕ) (roomForStatement : 2100+64*maxRoots+145+(18+46*(2*maxRoots)) ≤ base)
    (tickBound : NativeFinalReconstructionBudget.goldScalarTickGrowth (18+149*(2*maxRoots)) ≤ tick)
    (wordBound : 8 ≤ tick) (small : roots.length ≤ maxRoots) (initialBytes : child.input.length ≤ 2048)
    (compiled : (run (protocol fits requests n multiplicities roots rootFits 7 f g child) w).run.1 = some ready)
    (proof : NativeScalarBatchPreflight.Proof) :
    let parent := ready.equality.transcript
    let result := (run (NativeScalarBatchVerifier.verifyPrefix t parent ready.statement proof) w).run
    let key := base+1470*f+760*g+tick*t
    parent.input.length ≤ 2100+64*maxRoots+1470*f+760*g ∧ (NativeScalarBatchWire.statementCodec.encode ready.statement).length ≤ 18+46*(2*maxRoots) ∧
      result.2.length ≤ 3*t ∧ observationWork result.2 ≤ 3*t*(key+1) ∧ result.1.state.transcript.input.length ≤ key := by
  intro parent result key
  have c := protocol_contract _ _ _ _ _ _ _ _ _ _ _ _ compiled
  obtain ⟨selected,ended,machineAt,_⟩ := c.lookup
  let initial := NativeLookupBatch.initial (K := Goldilocks3)
    (NativeLookupBatch.schedule fits (fun i => (requests i).sampling)) child
  have bounds := (NativeBabyBearLookupLogBudget.batchSteps_bounds goldilocksBasis 7 f initial w 2048 0 initialBytes).2
  change (NativeLookupBatch.execute goldilocksBasis 7 f initial w).1.control = .finished selected at ended
  rw [ended] at bounds
  have room : selected.input.length ≤ 2048+f*NativeBabyBearLookupLogBudget.batchTickGrowth 3 7 := bounds
  have rootBytes : (NativeRootMessage.encode roots rootFits).length ≤ 9+64*maxRoots := by
    rw [NativeRootMessage.encode_length]
    have h := NativeUsizeMessage.encode_length (⟨_,rootFits⟩ : NativeUsizeMessage.Usize)
    omega
  have eq := (NativeBabyBearLookupLogBudget.equality_request_uniform goldilocksBasis 7 n.val g selected roots rootFits
    w _ (9+64*maxRoots) room rootBytes).2
  have start : parent.input.length ≤ 2100+64*maxRoots+1470*f+760*g := by
    change ready.equality.transcript.input.length ≤ _
    rw [c.child,machineAt]
    apply eq.trans
    rw [show NativeBabyBearLookupLogBudget.batchTickGrowth 3 7 = 1470 by decide +kernel,
      show NativeBabyBearLookupLogBudget.equalityTickGrowth 3 7 = 760 by decide +kernel,
      show NativeLookupEquality.rootsLabel.length = 26 by decide +kernel]
    omega
  have jobs := c.rootCount
  obtain ⟨same,total⟩ := c.dimensions
  have count : ready.statement.infos.val.length ≤ 2*maxRoots := by omega
  have wire := short_statement ready.statement (2*maxRoots) ⟨count,by omega⟩
  have infos := (NativeSharedLookupStatement.build_spec _ _ _ _ _ c.built).1
  have degrees (i : Info) (mem : i ∈ ready.statement.infos.val) : i.maxMultiplicands.val ≤ 4 := by
    rw [infos] at mem
    obtain ⟨r,_,rep⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,pair⟩ := List.mem_flatMap.mp rep
    simp only [NativeSharedLookupStatement.pair,List.mem_cons,List.not_mem_nil,or_false] at pair
    rcases pair with rfl | rfl
    · exact (by decide : 1 ≤ 4)
    · split <;> first | exact (by decide : 3 ≤ 4) | exact (by decide : 4 ≤ 4)
  refine ⟨start,wire,?_⟩
  cases began : NativeScalarBatchPreflight.beginVerify parent ready.statement proof with
  | error reason =>
    simp only [result,NativeScalarBatchVerifier.verifyPrefix,NativeScalarBatchVerifier.run_steps]
    have bad := NativeScalarBatchVerifier.initial_failure _ _ _ _ began
    rw [NativeScalarBatchVerifier.execute_terminal _ _ _ _ _ (.inr ⟨.reject reason,by rw [bad]⟩),bad]
    exact ⟨Nat.zero_le _,Nat.zero_le _,start.trans (by dsimp only [key]; omega)⟩
  | ok transcript =>
    have shape := ((NativeScalarBatchPreflight.beginVerify_ok_iff _ _ _ _).mp began).1
    have meter := NativeFinalReconstructionBudget.gold_lookup_scalar_input_work_budget t parent ready.statement proof w (18+149*(2*maxRoots))
      (fun m b packet accepted => by
        obtain ⟨idx,generated⟩ := NativeFinalReconstructionBudget.gold_lookup_scalar_prepared_packet_origin _ _ _ _ _ accepted
        exact short_round _ _ (2*maxRoots) count degrees shape _ _ generated)
    dsimp only at meter
    have scale := Nat.mul_le_mul_left t tickBound
    have words := Nat.mul_le_mul_left t wordBound
    rw [Nat.mul_comm t tick] at scale words
    have label : NativeScalarBatchWire.statementLabel.length ≤ 128 := by decide +kernel
    have domain : (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length = 34 := by decide +kernel
    have endBound : parent.input.length + (17+NativeScalarBatchWire.statementLabel.length+
        (NativeScalarBatchWire.statementCodec.encode ready.statement).length) +
        t*NativeFinalReconstructionBudget.goldScalarTickGrowth (18+149*(2*maxRoots)) ≤ key := by dsimp only [key]; omega
    have top := max_le endBound (show (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length+t*8 ≤ key by
      rw [domain]; dsimp only [key]; omega)
    have bytes := meter.1.2.trans (Nat.mul_le_mul_left t (Nat.mul_le_mul_left 3 top))
    exact ⟨meter.1.1,(Nat.add_le_add meter.1.1 bytes).trans_eq (by ring),meter.2.trans endBound⟩

theorem collector_scalar_cost {count : ℕ} (fits : count ≤ 2^64)
    (requests : Fin count → NativeSharedLookupStatement.Request) (n : NativeUsizeMessage.Usize)
    (multiplicities : List (List NativeFieldRepresentation.GoldWord)) (roots : List NativeRootMessage.Digest)
    (rootFits : roots.length < 2^64) (f g t : ℕ) (child : Transcript) (w : World) (ready : Ready n.val)
    (small : roots.length ≤ 8) (initialBytes : child.input.length ≤ 2048)
    (compiled : (run (protocol fits requests n multiplicities roots rootFits 7 f g child) w).run.1 = some ready)
    (proof : NativeScalarBatchPreflight.Proof) :
    let parent := ready.equality.transcript
    let result := (run (NativeScalarBatchVerifier.verifyPrefix t parent ready.statement proof) w).run
    let key := 4096+1470*f+760*g+4096*t
    parent.input.length ≤ 2612+1470*f+760*g ∧ (NativeScalarBatchWire.statementCodec.encode ready.statement).length ≤ 754 ∧
      result.2.length ≤ 3*t ∧ observationWork result.2 ≤ 3*t*(key+1) ∧ result.1.state.transcript.input.length ≤ key := by
  exact collector_scalar_budget fits requests n multiplicities roots rootFits f g t child w ready 8 4096 4096
    (by decide) (by decide +kernel) (by decide) small initialBytes compiled proof

/-- At the radix entry point, checked multiplicity and root dimensions
connect the scalar verifier to the same compiled child that registration returned. -/
theorem comparison_scalar_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (f g t : ℕ) (prepared : NativeSharedLookupExecution.Preparation) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g) w).run.1.1 = some prepared →
    let ready := prepared.2.2
    let result := (run (NativeScalarBatchVerifier.verifyPrefix t ready.equality.transcript ready.statement l.proof.algebra) w).run
    let key := 4096+1470*f+760*g+4096*t
    ready.equality.transcript.input.length ≤ 2612+1470*f+760*g ∧
      (NativeScalarBatchWire.statementCodec.encode ready.statement).length ≤ 754 ∧
      result.2.length ≤ 3*t ∧ observationWork result.2 ≤ 3*t*(key+1) ∧ result.1.state.transcript.input.length ≤ key := by
  intro l success
  have erased := congrArg Prod.fst (NativeRegisteredLookup.begin_erasure NativeGoldBlockCode.description.row
    l.registry l.helper l.parent l.requests l.proof f g w)
  obtain ⟨geom,launched,rfl,_,numeric,started⟩ := NativeSharedLookupParent.begin_spec _ _ _ _ _ _ _ _ _ _
    (erased.symm.trans success)
  obtain ⟨state,ready⟩ := launched
  let parent := (run (NativeSharedLookupParent.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run.1.1
  obtain ⟨_,shape,_,compiled⟩ := NativeSharedLookupChild.launch_spec _ _ _ _ _ _ _ _ parent w state ready started
  have cap := (NativeFinalReconstructionBudget.gold_lookup_child_start_input_work_budget parent l.proof.multiplicities w
    _ (Nat.le_refl _)).2.2
  rw [NativeSharedLookupChild.run_start] at cap
  have reps := (NativeSharedLookupPreflight.preflight_spec _ _ _ _ numeric).repetitions
  rw [NativeSharedLookupParent.models_list] at reps
  simp only [List.map_map] at reps
  change geom.repetitions.val = (reached.requests.val.map (fun j => j.config.repetitions.val)).sum at reps
  have formed := (NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran).2.2.2.2.1
  obtain ⟨digits,_,n,related⟩ := NativeGoldRadixConstruction.requests_spec _ _ formed
  have total := NativeGoldRadixChildFrames.sum_repetitions _ _ related
  rw [List.length_range,←n,one,Nat.mul_one] at total
  have counts := (comparison_counts ctx b roles single batch mem w reached out ran).1
  exact collector_scalar_cost _ _ _ _ _ _ f g t _ w ready (shape.roots.le.trans
    (reps.le.trans (total.le.trans counts))) cap compiled l.proof.algebra

/-- A completed or rejected scalar verification preserves the exact log
when the caller gives it more ticks. -/
theorem scalar_terminal_extra (statement : Statement) (proof : NativeScalarBatchPreflight.Proof)
    (parent : Transcript) (t extra : ℕ) (w : World) :
    let check := fun fuel => (run (NativeScalarBatchVerifier.verifyPrefix fuel parent statement proof) w).run
    ((∃ claims, (check t).1.control = .finished claims) ∨ ∃ error, (check t).1.control = .failed error) →
      check (t+extra) = check t := by
  simp only [NativeScalarBatchVerifier.verifyPrefix,NativeScalarBatchVerifier.run_steps,NativeScalarBatchVerifier.execute_add]
  intro done
  rw [NativeScalarBatchVerifier.execute_terminal _ _ _ _ _ done,List.append_nil]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
