module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup deploy keyRoots)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open NativeRootMessage (Digest)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (initial : M)

/-- Oracle observations of one submitted byte string, after trusted setup. -/
def wireLog (w : World) (bytes : Input) :=
  (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run.2

theorem wireLog_of_parse_failure (w : World) (bytes : Input)
    (failed : NativeExactCodec.read requestCodec bytes = none) : wireLog ctx key initial w bytes = [] := by
  simp only [wireLog,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,verifyProgram,deploy,decode,failed,
    Option.map_none]

/-- It suffices to check both costs on canonical packets, even when verification
of a parsed packet fails. Parsing any other request issues no oracle calls. -/
theorem canonical_request_costs (reads volume : ℕ)
    (bounded : ∀ (w : World) (p : Packet Unit),
      let bytes := requestCodec.encode p
      let log := wireLog ctx key initial w bytes
      log.length ≤ reads*(1+bytes.length) ∧ observationWork log ≤ volume*(1+bytes.length)) :
    verifierLengthBound ctx key (decode initial) reads ∧ verifierVolumeBound ctx key (decode initial) volume := by
  have each (w : World) (bytes : Input) :
      let log := wireLog ctx key initial w bytes
      log.length ≤ reads*(1+bytes.length) ∧ observationWork log ≤ volume*(1+bytes.length) := by
    cases parsed : NativeExactCodec.read requestCodec bytes with
    | none =>
      rw [wireLog_of_parse_failure ctx key initial w bytes parsed]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | some p => exact (NativeExactCodec.read_sound requestCodec bytes p parsed) ▸ bounded w p
  exact ⟨fun w b => (each w b).1,fun w b => (each w b).2⟩

theorem canonical_request_work_128 (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (bounded : ∀ (w : World) (p : Packet Unit),
      let bytes := requestCodec.encode p
      let log := wireLog ctx key initial w bytes
      log.length ≤ 500*(1+bytes.length) ∧ observationWork log ≤ 2^28*(1+bytes.length)) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  obtain ⟨reads,volume⟩ := canonical_request_costs ctx key initial 500 (2^28) bounded
  exact cached_external_work_of_request_costs ctx key (decode initial) a coins dummy cache reachable backend reads volume

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
