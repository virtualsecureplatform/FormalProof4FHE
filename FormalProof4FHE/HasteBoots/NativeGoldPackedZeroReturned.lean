module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
@[expose] public section

/-! Returned native packed subclaims, derived from initialization and an
actual successful execution. No geometry, round-chain, sampled-draw or
polynomial certificate is supplied to these initialized endpoints. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroDimensions
open NativeGoldPackedZeroProgress
open NativeGoldPackedZeroWire (Statement Proof)
open NativeGoldCoefficientsQuery (Pair)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

structure Contract {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (machine : Machine) (first : Pair) (output : List Subclaim) : Prop where
  progress : After geometry machine
  complete : machine.state.round = geometry.first.numVariables.val-1
  firstAt : machine.state.firstPair = some first
  actual : claims statement machine first = some output
  count : output.length = statement.val.length
  ordered : List.Forall₂ (fun entry claim => claim.query = first::machine.state.tail ∧ claim.expected = entry.2 ∧
    NativeGoldPackedPublicEquality.evaluate entry.1.1.width.val entry.1.2 machine.state.mixing machine.state.tail = some claim.equality)
    ((statement.val.zip machine.state.equalities).zip machine.state.expected) output
  dimensions : ∀ claim ∈ output, claim.query = first::machine.state.tail ∧
    claim.query.length = geometry.first.numVariables.val ∧
    claim.expected.length = geometry.first.width.val ∧ claim.equality.length = geometry.first.width.val

theorem contract_of_finished {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (machine : Machine) (output : List Subclaim) (valid : Valid geometry machine)
    (finished : machine.control = .finished output) : ∃ first, Contract geometry machine first output := by
  simp only [Valid,finished] at valid
  obtain ⟨previous,complete,first,firstAt,actual⟩ := valid
  have equalities : machine.state.equalities.length = statement.val.length := previous.equalities.count.trans previous.done
  have expected : machine.state.expected.length = statement.val.length := previous.expectedCount.trans geometry.counts.symm
  have ordered := claims_related statement machine first output actual
  refine ⟨first,previous,complete,firstAt,actual,claims_length statement machine first output equalities expected actual,ordered,?_⟩
  intro claim member
  obtain ⟨entry,present,queryAt,expectedAt,equalityAt⟩ := related_right ordered claim member
  have outside := zip_members entry _ _ present
  have original := zip_members entry.1 _ _ outside.1
  have common := geometry.common entry.1.1 original.1
  have tail : machine.state.tail.length = geometry.first.numVariables.val-1 := by
    have pairs : machine.state.tail = machine.rounds.map CompletedRound.pair := previous.tail
    have rounds : machine.state.round = machine.rounds.length := previous.round
    rw [pairs,List.length_map,←rounds,complete]
  refine ⟨queryAt,?_,?_,?_⟩
  · rw [queryAt,List.length_cons,tail]
    have positive := geometry.positive
    omega
  · rw [expectedAt]
    exact previous.expectedWidths entry.2 outside.2
  · exact (NativeGoldPackedPublicEquality.evaluate_length entry.1.1.width.val entry.1.2 machine.state.mixing machine.state.tail
      claim.equality equalityAt).trans (congrArg (fun n : NativeUsizeMessage.Usize => n.val) common.2)

theorem initialized (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output) :
    ∃ bound infos, NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos) ∧
      ∃ geometry : Geometry statement proof, Valid geometry (execute statement proof fuel (initial transcript statement proof) world).1 := by
  cases accepted : NativeGoldPackedZeroPreflight.beginVerify transcript statement proof with
  | error reason =>
      have terminal := execute_terminal statement proof fuel (initial transcript statement proof) world
        (Or.inr ⟨.reject reason,by simp only [initial,accepted]⟩)
      rw [terminal] at finished
      simp only [initial,accepted] at finished
      cases finished
  | ok pair =>
      rcases pair with ⟨bound,infos⟩
      obtain ⟨geometry⟩ := preflight_geometry transcript bound statement proof infos accepted
      exact ⟨bound,infos,rfl,geometry,execute_valid geometry fuel _ world
        (initial_valid transcript bound statement proof infos accepted geometry)⟩

theorem returned (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output) :
    ∃ bound infos, NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos) ∧
      ∃ (geometry : Geometry statement proof) (first : Pair),
        Contract geometry (execute statement proof fuel (initial transcript statement proof) world).1 first output := by
  obtain ⟨bound,infos,accepted,geometry,valid⟩ := initialized transcript statement proof fuel world output finished
  obtain ⟨first,contract⟩ := contract_of_finished geometry _ output valid finished
  exact ⟨bound,infos,accepted,geometry,first,contract⟩

/-- Each actual stored round has its original ordinal and packet, checked
individual recurrence, raw update and matrix, and the canonical completed
field draw/receipt belonging to this same initialized execution. -/
theorem completed_round (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute statement proof fuel (initial transcript statement proof) world).1.rounds[position]? = some entry) :
    ∃ geometry : Geometry statement proof, RoundValid proof geometry.first.width.val position entry ∧
      NativeGoldPackedZeroFieldInvariant.DrawValid world entry.draw ∧
      (entry.draw.coefficients.values.map NativePrimeRequest.goldWord).length = geometry.first.width.val ∧
      ∀ value ∈ entry.draw.coefficients.values, (NativePrimeRequest.goldWord value).val = value ∧
        (NativePrimeRequest.goldWord value).val < NativeFields.goldilocksModulus := by
  obtain ⟨_,_,_,geometry,_,contract⟩ := returned transcript statement proof fuel world output finished
  obtain ⟨_,_,initialExpected,_,_,_,_,_,_,_,chain⟩ := contract.progress.origin
  have atIndex := chain_at proof geometry.first.width.val 0 initialExpected _ _ chain position entry found
  have round : RoundValid proof geometry.first.width.val position entry := by simpa only [Nat.zero_add] using atIndex
  have member := contract.progress.draws entry (List.mem_of_getElem? found)
  have draw := NativeGoldPackedZeroFieldInvariant.completed_draw world transcript statement proof fuel entry.draw member
  exact ⟨geometry,round,draw.1,draw.2.1.trans round.count,draw.2.2⟩

theorem individual_rounds (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute statement proof fuel (initial transcript statement proof) world).1.rounds[position]? = some entry) :
    ∃ geometry : Geometry statement proof,
      List.Forall₂ (fun certificate message => certificate.rest.val[entry.packet.round.val]? = some message)
        proof.val entry.packet.messages.val ∧
      List.Forall₂ (fun message prior => ∃ fits : prior.length < 2^64,
        NativeGoldPackedChecks.checkRound geometry.first.width.val message ⟨prior,fits⟩ = true)
        entry.packet.messages.val entry.priorExpected ∧
      List.Forall₂ (fun message updated => NativeGoldPackedBatchUpdate.evaluate message entry.challenges = some updated)
        entry.packet.messages.val entry.expected ∧
      entry.priorExpected.length = proof.val.length ∧ entry.expected.length = proof.val.length := by
  obtain ⟨_,_,_,geometry,_,contract⟩ := returned transcript statement proof fuel world output finished
  obtain ⟨_,_,initialExpected,_,_,_,_,_,_,initialized,chain⟩ := contract.progress.origin
  have round := chain_at proof geometry.first.width.val 0 initialExpected _ _ chain position entry found
  have counts := chain_counts_at proof geometry.first.width.val 0 initialExpected _ _ chain position entry found
  have initialCount := NativeGoldPackedFirstReduction.initialBatch_length _ proof _ _ initialExpected initialized
  have prior := counts.1.trans initialCount
  have expected := counts.2.trans initialCount
  have packet := packet_related proof entry.packet round.packet
  have sameCount := packet.length_eq.symm.trans prior.symm
  exact ⟨geometry,packet,checked_related _ _ _ sameCount round.checked,
    NativeGoldPackedBatchUpdate.update_related _ _ _ _ sameCount.symm round.updated,prior,expected⟩

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned
