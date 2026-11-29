module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
@[expose] public section

/-! Recover the original single tail message and complete raw claim vectors
from an initialized execution. Widths are propagated from the actual first
reduction along every original update, not assumed at the selected round. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance Proof Row)
open NativeGoldPackedZeroVerifier (CompletedRound Subclaim)
open NativeGoldSingleZeroVerifier (statement certificate execute initial)
open NativeGoldPackedZeroProgress (Chain)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

theorem chain_widths_at (proof : Proof) (width index : ℕ) (prior expected : List (List GoldWord))
    (entries : List CompletedRound) (chain : Chain proof width index prior entries expected)
    (widths : ∀ row ∈ prior, row.length = width)
    (samples : ∀ entry ∈ entries, entry.challenges.length = width)
    (position : ℕ) (entry : CompletedRound) (found : entries[position]? = some entry) :
    (∀ row ∈ entry.priorExpected, row.length = width) ∧ ∀ row ∈ entry.expected, row.length = width := by
  induction entries generalizing index prior position with
  | nil => simp only [List.getElem?_nil] at found; cases found
  | cons head rest ih =>
      rcases chain with ⟨linked,valid,later⟩
      have before : ∀ row ∈ head.priorExpected, row.length = width := by rw [linked]; exact widths
      have after := (NativeGoldPackedZeroDimensions.update_dimensions width _ _ _ _ before
        (samples head List.mem_cons_self) valid.updated).2
      cases position with
      | zero =>
          have same := Option.some.inj found
          subst entry
          exact ⟨before,after⟩
      | succ position =>
          exact ih (index+1) head.expected later after
            (fun next member => samples next (List.mem_cons_of_mem head member)) position found

structure Facts (shape : Shape) (proof : Instance) (position : ℕ) (entry : CompletedRound)
    (message : Row) (prior next : List GoldWord) : Prop where
  original : proof.rest.val[position]? = some message
  packet : entry.packet.messages.val = [message]
  before : entry.priorExpected = [prior]
  after : entry.expected = [next]
  priorSize : prior.length = shape.width.val
  nextSize : next.length = shape.width.val
  sampleSize : entry.challenges.length = shape.width.val
  checked : ∃ fits : prior.length < 2^64, NativeGoldPackedChecks.checkRound shape.width.val message ⟨prior,fits⟩ = true
  evaluated : NativeGoldPackedBatchUpdate.evaluate message entry.challenges = some next

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    ∃ message prior next, Facts shape proof position entry message prior next := by
  obtain ⟨_,_,_,geometry,_,contract,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world output finished
  obtain ⟨_,_,initialExpected,_,_,_,_,_,_,initialized,chain⟩ := contract.progress.origin
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  have round := (NativeGoldSingleZeroReturned.completed_round parent shape proof fuel world output finished position entry found).1
  have counts := NativeGoldPackedZeroProgress.chain_counts_at (certificate proof) geometry.first.width.val 0 initialExpected _ _ chain position entry found
  have initialDimensions := NativeGoldPackedZeroDimensions.initialBatch_dimensions _ (certificate proof) _ _ initialExpected initialized
  have priorCount : entry.priorExpected.length = 1 := counts.1.trans initialDimensions.1
  have nextCount : entry.expected.length = 1 := counts.2.trans initialDimensions.1
  have initialWidths : ∀ row ∈ initialExpected, row.length = shape.width.val := by
    simpa only [firstAt] using initialDimensions.2
  have chainAt : Chain (certificate proof) shape.width.val 0 initialExpected
      (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds
      (execute shape proof fuel (initial parent shape proof) world).1.inner.state.expected := by
    simpa only [firstAt] using chain
  have samples : ∀ next ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds,
      next.challenges.length = shape.width.val := by
    intro next member
    obtain ⟨index,atIndex⟩ := List.mem_iff_get.mp member
    have atOption : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[index.val]? = some next := by
      rw [List.getElem?_eq_getElem index.isLt]
      exact congrArg some (by simpa only [List.get_eq_getElem] using atIndex)
    have actual := NativeGoldSingleZeroReturned.completed_round parent shape proof fuel world output finished index.val next atOption
    exact (congrArg List.length actual.1.values).trans actual.2.2
  have dimensions := chain_widths_at (certificate proof) shape.width.val 0 initialExpected _ _ chainAt initialWidths samples position entry found
  obtain ⟨prior,priorAt⟩ := List.length_eq_one_iff.mp priorCount
  obtain ⟨next,nextAt⟩ := List.length_eq_one_iff.mp nextCount
  have packet := NativeGoldPackedZeroDimensions.packet_related (certificate proof) entry.packet round.packet
  have packetCount : entry.packet.messages.val.length = 1 := packet.length_eq.symm
  obtain ⟨message,messageAt⟩ := List.length_eq_one_iff.mp packetCount
  have original : proof.rest.val[position]? = some message := by
    rw [messageAt] at packet
    cases packet with
    | cons head tail => simpa only [round.ordinal] using head
  have sameCount : entry.packet.messages.val.length = entry.priorExpected.length := packetCount.trans priorCount.symm
  have checked := NativeGoldPackedZeroDimensions.checked_related shape.width.val _ _ sameCount round.checked
  have evaluated := NativeGoldPackedBatchUpdate.update_related _ _ _ _ sameCount.symm round.updated
  rw [messageAt,priorAt] at checked
  rw [messageAt,nextAt] at evaluated
  refine ⟨message,prior,next,original,messageAt,priorAt,nextAt,?_,?_,samples entry (List.mem_of_getElem? found),?_,?_⟩
  · exact dimensions.1 prior (by rw [priorAt]; exact List.mem_cons_self)
  · exact dimensions.2 next (by rw [nextAt]; exact List.mem_cons_self)
  · cases checked with | cons head tail => exact head
  · cases evaluated with | cons head tail => exact head

end FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData
