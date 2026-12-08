module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccounting
public import FormalProof4FHE.HasteBoots.CachedOracleResponse
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run bind)
open MeasureTheory ProbabilityTheory
noncomputable section

inductive Origin where
  | setup
  | attacker (tick : ℕ)
  | verifier (tick : ℕ)
  deriving DecidableEq

variable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)

def taggedTrace (e : Tape × World) : ℕ → List (Origin × Observation)
  | 0 => (run setup e.2).run.2.map (Origin.setup, ·)
  | n+1 =>
      let d := (run setup e.2).run.1
      let s := state bundle d a e n
      let source := if calls a s then Origin.verifier n else Origin.attacker n
      taggedTrace e n ++ (run (advanceProgram bundle d a e.1 s) e.2).run.2.map (source, ·)

theorem erase_trace (e : Tape × World) (n : ℕ) :
    (taggedTrace bundle setup a e n).map Prod.snd = (run (prefixProgram bundle setup a e.1 n) e.2).run.2 := by
  induction n with
  | zero =>
    simp only [taggedTrace,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.map_map]
    exact List.map_id _
  | succ n ih =>
    simp only [taggedTrace,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value,List.map_append,ih,run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.map_map]
    simp

/-- Coordinates distinguish the two oracle primitives, offsets and partial reads.
Starts and zero-length reads expose no bytes. -/
def firstSource (log : List (Origin × Observation)) (c : InputIndexedOracle.Coordinate) : Option Origin :=
  (log.find? (fun entry => decide (c ∈ ObservationReplay.coordinates entry.2))).map Prod.fst

theorem source_missing_iff (log : List (Origin × Observation)) (c : InputIndexedOracle.Coordinate) :
    firstSource log c = none ↔ c ∉ ObservationReplay.footprint (log.map Prod.snd) := by
  simp [firstSource,ObservationReplay.footprint,List.find?_eq_none,Option.map_eq_none_iff]
  exact ⟨fun h b a => h a b, fun h a b => h b a⟩

/-- The state before a primitive inside this tick. Earlier rejected requests,
setup and prequeries all contribute their actual coordinates to the posterior. -/
def primitivePrefix (t : Tape) (n fuel : ℕ) (world : World) :=
  run (prefixProgram bundle setup a t n) world >>= fun (d,s) =>
    OracleProgram.runPrefix fuel (advanceProgram bundle d a t s) world

theorem primitive_replay (t : Tape) (n fuel : ℕ) :
    ObservationReplay.Replayable (primitivePrefix bundle setup a t n fuel) :=
  ObservationReplay.bind_replay (OracleProgram.run_replay _) (fun _ => OracleProgram.prefix_replay _ _)

theorem primitive_response (t : Tape) (n fuel : ℕ) (world : World) {k : ℕ}
    (coords : Fin k → InputIndexedOracle.Coordinate) (distinct : Function.Injective coords) :
    let past := primitivePrefix bundle setup a t n fuel
    (law[|{other | (past other).run = (past world).run}]).map (CachedOracleResponse.observe coords) =
      (uniformOn (Set.univ : Set (Fin k → InputIndexedOracle.Byte))).map
        (CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world coords) :=
  CachedOracleResponse.execution_response (primitive_replay bundle setup a t n fuel) world coords distinct

/-- Exact conditional probability of hitting a prefix-fixed finite target set
at still unseen coordinates. This applies to SHA-512 and SHAKE slices. -/
theorem primitive_fresh_targets (t : Tape) (n fuel : ℕ) (world : World) {k : ℕ}
    (coords : Fin k → InputIndexedOracle.Coordinate) (distinct : Function.Injective coords)
    (targets : Finset (Fin k → InputIndexedOracle.Byte))
    (fresh : ∀ i, coords i ∉ ObservationReplay.footprint (primitivePrefix bundle setup a t n fuel world).run.2) :
    let past := primitivePrefix bundle setup a t n fuel
    (law[|{other | (past other).run = (past world).run}])
      {other | CachedOracleResponse.observe coords other ∈ targets} = (targets.card : ENNReal)/256^k := by
  intro past
  rw [ObservationReplay.fiber_eq_assignment (primitive_replay bundle setup a t n fuel) world]
  have h := congrArg (fun m : Measure (Fin k → InputIndexedOracle.Byte) => m (targets : Set _))
    (CachedOracleResponse.fresh_response _ world coords distinct fresh)
  rw [Measure.map_apply (CachedOracleResponse.observe_measurable coords) targets.measurableSet] at h
  rw [show (Set.univ : Set (Fin k → InputIndexedOracle.Byte)) = (↑(Finset.univ : Finset (Fin k → InputIndexedOracle.Byte)) : Set _) by simp,
    uniformOn_apply_finset] at h
  simpa only [Finset.univ_inter,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    Set.preimage,Finset.mem_coe] using h

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
