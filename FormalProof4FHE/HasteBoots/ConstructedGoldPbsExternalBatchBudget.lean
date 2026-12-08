module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchCount
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
open scoped Classical
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def tickPrice (d : Deployment M) (s : PrivateCoinByteMachine.State) : ℕ :=
  if calls a s then 1 + (s.machine.tapes 0).length else PrivateCoinByteMachine.tickCost a.code d.publicData s

def paidWork (n : ℕ) (e : Tape × World) : ℕ :=
  let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
  tickPrice a old.1 old.2

theorem paidWork_measurable (n : ℕ) : Measurable (paidWork ctx key decode a n) := by
  intro event _
  exact PrivateCoinScores.event_measurable (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle
    (setup ctx key decode) a t n)) (prefix_finite _ _ _ n) (fun r => tickPrice a r.1.1 r.1.2 ∈ event)

theorem paidWork_fixed (n k : ℕ) (t : Tape) (w other : World)
    (same : batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k) :
    paidWork ctx key decode a n (t,other) = paidWork ctx key decode a n (t,w) := by
  let pre := setup ctx key decode
  have agree := (primitive_replay ctx.bundle pre a t n k).truthful other
  change ∀ obs ∈ (batchPacket ctx key decode a (t,other) n k).2, _ at agree
  rw [same] at agree
  have sub : (run (prefixProgram ctx.bundle pre a t n) w).run.2 ⊆ (batchPacket ctx key decode a (t,w) n k).2 := by
    simp only [batchPacket,primitivePrefix,ObservationReplay.run_bind]
    exact List.subset_append_left _ _
  have old := (OracleProgram.run_replay (prefixProgram ctx.bundle pre a t n)).replay w other
    (fun obs h => agree obs (sub h))
  exact congrArg (fun r => tickPrice a r.1.1 r.1.2) old

theorem paidWork_total (e : Tape × World) :
    ∑' n, (paidWork ctx key decode a n e : ENNReal) ≤
      ⨆ n, ((state ctx.bundle (run (setup ctx key decode) e.2).run.1 a e n).work : ENNReal) := by
  let d := (run (setup ctx key decode) e.2).run.1
  have step (s : PrivateCoinByteMachine.State) : s.work + tickPrice a d s = (advance ctx.bundle d a e s).work := by
    unfold tickPrice advance
    split
    · rfl
    · rw [PrivateCoinByteMachine.tick_work_eq]
  have total (n : ℕ) : ∑ i ∈ Finset.range n, paidWork ctx key decode a i e ≤ (state ctx.bundle d a e n).work := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      apply (Nat.add_le_add_right ih _).trans
      simp only [paidWork,prefix_value]
      exact (step _).le
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  exact (by exact_mod_cast total n : (∑ i ∈ Finset.range n, (paidWork ctx key decode a i e : ENNReal)) ≤
    ((state ctx.bundle d a e n).work : ENNReal)).trans (le_iSup (fun j => ((state ctx.bundle d a e j).work : ENNReal)) n)

/-- Eligible primitive positions up to a role-specific multiple of the
actual work paid on this tick. A stopped zero-cost tick receives no budget. -/
def fundedRead (quota : ℕ) (role : Fin 4) (n k : ℕ) : Set (Tape × World) :=
  {e | batchEligible ctx role (batchPacket ctx key decode a e n k) ∧
    batchCount ctx key decode a role e n k < quota * paidWork ctx key decode a n e}

theorem fundedRead_measurable (quota : ℕ) (role : Fin 4) (n k : ℕ) :
    MeasurableSet (fundedRead ctx key decode a quota role n k) := by
  exact (PrivateCoinScores.event_measurable (fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k)
    (primitive_finite _ _ _ n k) (batchEligible ctx role)).inter
    (measurableSet_lt (measurable_batchCount ctx key decode a role n k)
      (measurable_const.mul (paidWork_measurable ctx key decode a n)))

theorem fundedRead_count (quota : ℕ) (role : Fin 4) (n : ℕ) (e : Tape × World) :
    ∑' k, (fundedRead ctx key decode a quota role n k).indicator (fun _ => (1 : ENNReal)) e ≤
      (quota * paidWork ctx key decode a n e : ℕ) := by
  let cap := quota * paidWork ctx key decode a n e
  let count := batchCount ctx key decode a role e n
  have partialSum (m : ℕ) : ∑ k ∈ Finset.range m, (if e ∈ fundedRead ctx key decode a quota role n k then 1 else 0) =
      min (count m) cap := by
    induction m with
    | zero => simp [count,batchCount]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      by_cases yes : batchEligible ctx role (batchPacket ctx key decode a e n k) <;>
        by_cases within : batchCount ctx key decode a role e n k < quota * paidWork ctx key decode a n e <;>
        simp [fundedRead,count,cap,batchCount,yes,within] <;> omega
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro m
  have h := (partialSum m).le.trans (Nat.min_le_right _ _)
  convert (Nat.cast_le (α := ENNReal).mpr h) using 1
  simp [Set.indicator]

theorem funded_batch_probability (coins : Measure Tape) (quota : ℕ) (role : Fin 4) (n k : ℕ) (dummy : Digest) :
    let gate := fundedRead ctx key decode a quota role n k
    (coins.prod law) (gate ∩ {e | batchAt ctx key decode a e n k role dummy}) ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * (coins.prod law) gate := by
  intro gate
  have hm := fundedRead_measurable ctx key decode a quota role n k
  apply gated_batch_product ctx key decode a coins n k role dummy gate hm
  intro t w other same
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [show batchPacket ctx key decode a (t,other) n k = _ from same,
    batchCount_fixed ctx key decode a role t n k w other same,paidWork_fixed ctx key decode a n k t w other same]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
