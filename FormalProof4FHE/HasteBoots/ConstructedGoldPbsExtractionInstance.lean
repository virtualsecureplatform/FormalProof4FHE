module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTailKernel
@[expose] public section

/-! The final extraction ZeroCheck as a relation instance of the relation
kernels. Its candidates at a first read are, for each source key directly
mentioned by the stream input, the three extraction factors of
`ConstructedGoldPbsHidingKernel.candidate` with the two public tables decoded
from the input.

Claimed: the size bound of the instance, and that every hazard of the
specialised kernels `ConstructedGoldPbsHidingKernel` and
`ConstructedGoldPbsTailKernel` is a hazard of the relation kernels for this
instance at the same rates (`hiding_hazard`, `tail_hazard`). Not claimed: any
probability bound; the existing extraction bounds are not re-derived here. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExtractionInstance
open ConstructedGoldPbsAlgebraicWork (parameters stage back)
open ConstructedGoldPbsHidingKernel (stage_small stage_width)
open NativeGoldRelationCandidates (Member Candidates)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program runPrefix)
noncomputable section

open Classical in
/-- The relation instance of the final extraction ZeroCheck. -/
def candidates (bundle : Bundle) (dummy : Digest) : Candidates :=
  fun history input =>
    if length : (parameters bundle).code.messageLength.val = 2^back bundle then
      match decodeTables input with
      | none => []
      | some tables => (NativeParentLedger.direct input).map (fun key =>
          (⟨stage bundle,ConstructedGoldPbsHidingKernel.candidate bundle dummy length history key tables⟩ : Member))
    else []

theorem candidates_size (bundle : Bundle) (dummy : Digest) (history : List Observation) (input : Input) :
    (candidates bundle dummy history input).length ≤ input.length := by
  unfold candidates
  split
  · split
    · exact Nat.zero_le _
    · rw [List.length_map]
      exact NativeRootMentionSize.direct_size input
  · exact Nat.zero_le _

/-- A hiding hazard of the specialised kernel is a hazard of the relation kernel. -/
theorem hiding_hazard {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World)
    (occurred : ConstructedGoldPbsHidingKernel.Hazard program bundle dummy position world) :
    NativeGoldRelationHidingKernel.Hazard program (candidates bundle dummy) ConstructedGoldPbsHidingKernel.rate position world := by
  obtain ⟨key,⟨witness⟩⟩ := occurred
  have listed : (⟨stage bundle,ConstructedGoldPbsHidingKernel.candidate bundle dummy witness.length
      (runPrefix position program world).run.2 key witness.tables⟩ : Member) ∈
      candidates bundle dummy (runPrefix position program world).run.2
        (NativeGoldPackedZeroFieldInvariant.fieldPhase witness.draw.request).pending.input := by
    unfold candidates
    rw [dite_eq_left witness.length,witness.decoded]
    exact List.mem_map.mpr ⟨key,witness.mentioned,rfl⟩
  exact ⟨⟨stage bundle,ConstructedGoldPbsHidingKernel.candidate bundle dummy witness.length
    (runPrefix position program world).run.2 key witness.tables⟩,⟨{
    parent := witness.parent
    proof := witness.proof
    fuel := witness.fuel
    output := witness.output
    finished := witness.finished
    framed := witness.framed
    small := stage_small bundle
    positive := by rw [stage_width bundle]; decide
    history := witness.history
    draw := witness.draw
    first := witness.first
    claim := witness.claim
    points := witness.points
    facts := witness.facts
    read := witness.read
    atPosition := witness.atPosition
    listed := listed
    degree := witness.degree
    count := witness.count
    widths := witness.widths
    charge := by
      rw [stage_width bundle]
      exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (by exact_mod_cast (show witness.degree+1 ≤ 15 by
        have := witness.small
        omega)) _) 4
    admitted := witness.admitted
    nonzero := witness.nonzero
    bounded := witness.bounded
    hides := witness.hides
    safe := witness.safe
    collisionSafe := witness.collisionSafe }⟩⟩

/-- A tail hazard of the specialised kernel is a hazard of the relation kernel. -/
theorem tail_hazard {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (position : ℕ) (world : World)
    (occurred : ConstructedGoldPbsTailKernel.Hazard program bundle dummy position world) :
    NativeGoldRelationTailKernel.Hazard program (candidates bundle dummy) 8 ConstructedGoldPbsTailKernel.roundRate
      position world := by
  obtain ⟨key,round,⟨witness⟩⟩ := occurred
  have listed : (⟨stage bundle,ConstructedGoldPbsHidingKernel.candidate bundle dummy witness.length
      (runPrefix position program world).run.2 key witness.tables⟩ : Member) ∈
      candidates bundle dummy (runPrefix position program world).run.2
        (NativeGoldPackedZeroFieldInvariant.fieldPhase witness.entry.draw.request).pending.input := by
    unfold candidates
    rw [dite_eq_left witness.length,witness.decoded]
    exact List.mem_map.mpr ⟨key,witness.mentioned,rfl⟩
  exact ⟨⟨stage bundle,ConstructedGoldPbsHidingKernel.candidate bundle dummy witness.length
    (runPrefix position program world).run.2 key witness.tables⟩,round,⟨{
    parent := witness.parent
    proof := witness.proof
    fuel := witness.fuel
    output := witness.output
    finished := witness.finished
    framed := witness.framed
    small := stage_small bundle
    inRange := by rw [ConstructedGoldPbsTailKernel.stage_variables bundle]
    history := witness.history
    draw := witness.draw
    first := witness.first
    claim := witness.claim
    points := witness.points
    facts := witness.facts
    front := witness.front
    entry := witness.entry
    later := witness.later
    ordered := witness.ordered
    atRound := witness.atRound
    message := witness.message
    prior := witness.prior
    next := witness.next
    roundFacts := witness.roundFacts
    read := witness.read
    atPosition := witness.atPosition
    listed := listed
    degree := witness.degree
    messageSize := witness.messageSize
    charge := by
      rw [stage_width bundle]
      exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right
        (by exact_mod_cast ConstructedGoldPbsTailKernel.degree_small witness) _) 4
    admitted := witness.admitted
    nonzero := witness.nonzero
    bounded := witness.bounded
    roots := witness.roots
    safe := witness.safe
    collisionSafe := witness.collisionSafe }⟩⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExtractionInstance
