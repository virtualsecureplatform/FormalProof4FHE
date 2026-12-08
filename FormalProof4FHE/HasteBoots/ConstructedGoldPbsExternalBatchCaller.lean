module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchAdaptive
public import FormalProof4FHE.HasteBoots.PrivateCoinByteLogWork
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run runPrefix)
open MeasureTheory
open scoped Classical
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

private theorem count_le_depth (role : Fin 4) (e : Tape × World) (n k : ℕ) :
    batchCount ctx key decode a role e n k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold batchCount
    split <;> omega

/-- An ordinary attacker tick pays for every native batch hazard at every
primitive depth. It can seed later requests even if the verifier has yet to
receive any submission. -/
theorem caller_batch_funded (e : Tape × World) (n k : ℕ) (role : Fin 4) (dummy : Digest)
    (caller : e ∉ sent ctx.bundle (setup ctx key decode) a n)
    (bad : batchAt ctx key decode a e n k role dummy) :
    e ∈ fundedBatchFailure ctx key decode a (batchQuota role) role dummy := by
  let pre := setup ctx key decode
  let old := (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1
  have noCall : calls a old.2 = false := by
    change calls a (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1.2 = false
    rw [prefix_value (e := e)]
    simpa [sent] using caller
  let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
  have eligible := batchAt_eligible ctx key decode a e n k role dummy bad
  have depth : k < (run prog e.2).run.2.length := by
    by_contra! bounded
    have noRequest : CausalSeedExposure.request OracleProgramMachine.step (batchPacket ctx key decode a e n k).1 = none :=
      ProgramObservationClock.request_after_length prog e.2 k bounded
    have noRead : CausalStreamExposure.firstRead OracleProgramMachine.step (batchPacket ctx key decode a e n k) = none := by
      simp only [CausalStreamExposure.firstRead,noRequest]
    simp [batchEligible,NativeGoldBatchFieldExposure.select,NativeGoldBatchProfileColumnExposure.select,noRead] at eligible
  have cost : (run prog e.2).run.2.length ≤ paidWork ctx key decode a n e := by
    change (run (advanceProgram ctx.bundle old.1 a e.1 old.2) e.2).run.2.length ≤ tickPrice a old.1 old.2
    simp only [advanceProgram,tickPrice,noCall,Bool.false_eq_true,ite_false]
    exact PrivateCoinByteLogWork.tick_log_le_cost _ _ _ _ _
  have pos : 1 ≤ batchQuota role := by fin_cases role <;> decide
  have within := (count_le_depth ctx key decode a role e n k).trans_lt
    (depth.trans_le (cost.trans (Nat.le_mul_of_pos_left _ pos)))
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,⟨eligible,within⟩,bad⟩⟩

/-- All ordinary caller hazards plus the funded verifier hazards have the
same joint budget, so covering attacker prequeries spends no extra term. -/
theorem caller_and_funded_batch_lifetime (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ ({e | ∃ n k role, e ∉ sent ctx.bundle pre a n ∧ batchAt ctx key decode a e n k role dummy} ∪
      (⋃ role, fundedBatchFailure ctx key decode a (batchQuota role) role dummy)) ≤
        (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  apply (measure_mono (Set.union_subset _ (Set.Subset.refl _))).trans (adaptive_batch_457 ctx key decode a coins dummy)
  rintro e ⟨n,k,role,ordinary,bad⟩
  exact Set.mem_iUnion.mpr ⟨role,caller_batch_funded ctx key decode a e n k role dummy ordinary bad⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
