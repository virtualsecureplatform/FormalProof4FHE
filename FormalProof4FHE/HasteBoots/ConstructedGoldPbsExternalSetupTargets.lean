module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetupLaw
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTrace
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCases
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
open ConstructedGoldPbsExternalVerifier (Machine primitivePrefix primitive_replay prefixProgram setup_subset_history primitive_fresh_targets)
open ConstructedGoldClassicalStandardEntry (Context)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- SHA-512 digest values observed during setup, including internal nodes. -/
def setupTargets (log : List Observation) : Finset Digest :=
  (log.filterMap (fun obs => match obs with
    | .hash _ out => some (fun i : Fin 64 => out[i.val]?.getD 0)
    | _ => none)).toFinset

theorem setupTargets_card (log : List Observation) : (setupTargets log).card ≤ log.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

theorem hash_mem_setupTargets (log : List Observation) (input : Input) (digest : Digest)
    (observed : .hash input (List.ofFn digest) ∈ log) : digest ∈ setupTargets log := by
  apply List.mem_toFinset.mpr
  apply List.mem_filterMap.mpr
  refine ⟨_,observed,?_⟩
  apply congrArg some
  funext i
  change ((List.ofFn digest)[i.val]?).getD 0 = digest i
  simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte,Fin.eta,Option.getD_some]

/-- On every adaptive prefix fiber the complete trusted setup is already
determined, even for a service call selected using earlier rejection bits. -/
theorem setup_fixed_on_prefix {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (pre : OracleProgram.Program (ConstructedGoldPbsExternalVerifier.Deployment M))
    (a : Machine) (t : Tape) (n fuel : ℕ) (w other : World)
    (same : (primitivePrefix bundle pre a t n fuel other).run = (primitivePrefix bundle pre a t n fuel w).run) :
    (run pre other).run = (run pre w).run := by
  have sub : (run pre w).run.2 ⊆ (primitivePrefix bundle pre a t n fuel w).run.2 := by
    rw [primitivePrefix,ObservationReplay.run_bind]
    exact List.Subset.trans (setup_subset_history bundle pre a (t,w) n) (List.subset_append_left _ _)
  have truth := (primitive_replay bundle pre a t n fuel).truthful other
  rw [same] at truth
  exact (OracleProgram.run_replay pre).replay w other (fun obs h => truth obs (sub h))

/-- A fresh SHA-512 query hits any of the actual setup digests with conditional
probability at most 17190/2^512, including queries chosen after prior calls. -/
theorem fresh_hash_hits_setup {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M))
    (a : Machine) (t : Tape) (n fuel : ℕ) (w : World) (input : Input) :
    let pre := setup ctx key decode
    let past := primitivePrefix ctx.bundle pre a t n fuel
    (∀ i, CachedOracleResponse.hashCoordinates input i ∉ ObservationReplay.footprint (past w).run.2) →
    (law[|{other | (past other).run = (past w).run}])
      {other | InputIndexedOracle.sha512 other input ∈ setupTargets (run pre other).run.2} ≤ 17190/(2 : ENNReal)^512 := by
  intro pre past fresh
  rw [NativeShakeProjection.conditional_event_congr (primitive_replay ctx.bundle pre a t n fuel) w _
    (fun other => InputIndexedOracle.sha512 other input ∈ setupTargets (run pre w).run.2)
    (fun other same => by rw [setup_fixed_on_prefix ctx.bundle pre a t n fuel w other same])]
  have hit := primitive_fresh_targets ctx.bundle pre a t n fuel w (CachedOracleResponse.hashCoordinates input)
    (CachedOracleResponse.hash_distinct input) (setupTargets (run pre w).run.2) fresh
  change _ = _ at hit
  apply hit.le.trans
  rw [FreshReceiptTargetRisk.byte_power]
  apply ENNReal.div_le_div_right
  exact_mod_cast (setupTargets_card _).trans_eq (setup_count ctx key decode w)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetup
