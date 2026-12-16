module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRounds

@[expose] public section
/-! Seed prediction, prior digest collisions and frozen-cache agreement
are determined by the realized command log, including partial reads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLogRecovery
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open OracleProgramMachine (step)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history seen)
open WhirPrefixCongruence (logs first_same cache_same frozen prefix_data)
open WhirSeedPrefix (bad guess clash earlier predictions)
open WhirKeyCache (Selectors Stable)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache prior hit)
open scoped Classical
noncomputable section

variable {A : Type} {p r : Program A} (q : ℕ) {u : World}
    (eq : (run p (shared u)).run.2 = (run r (shared u)).run.2)

include eq in
theorem inputs (i : ℕ) :
    WhirFirstTouch.input step (history step i p u).1 =
      WhirFirstTouch.input step (history step i r u).1 := by
  unfold WhirFirstTouch.input
  simp only [history,OracleProgramMachine.take_run,(prefix_data _ _ _).2.1,eq]

include eq in
private theorem sameHit (i : ℕ) (s t : World → Finset Digest) (h : s u = t u) :
    u ∈ hit step p i s ↔ u ∈ hit step r i t := by
  simp only [hit,Set.mem_ofPred_eq,seen,logs i eq,first_same i eq,h]

include eq in
theorem seed (k : ℕ) : u ∈ bad step p q k ↔ u ∈ bad step r q k := by
  unfold bad guess clash
  simp only [Set.mem_union,Set.mem_iUnion]
  apply or_congr
  · apply exists_congr
    intro i
    apply sameHit eq
    simp only [predictions,inputs eq]
  · apply exists_congr
    intro i
    apply sameHit eq
    simp only [earlier,prior,logs i eq]

def loss (p : Program A) (pr ctx : Digest) (d : Selectors) : Set World :=
  {w | ¬ (Stable step p q pr ctx d w ∧ ¬ Collision (cache step p q w))} ∪ bad step p q 32

include eq in
theorem same (pr ctx : Digest) (d : Selectors) :
    u ∈ loss q p pr ctx d ↔ u ∈ loss q r pr ctx d := by
  simp only [loss,Set.mem_union,Set.mem_ofPred_eq,seed q eq,Stable,seen,
    logs q eq,frozen q eq,cache_same q eq]

theorem bound (p : Program A) (pr ctx : Digest) (d : Selectors) (hq : q ≤ 2^46) :
    law (loss q p pr ctx d) ≤ 1 / 2^369 + 1 / 2^163 := by
  refine (measure_union_le _ _).trans (add_le_add ?_
    ((WhirSeedPrefix.bound step p q 32 le_rfl).trans (WhirSeedPrefix.full32 q hq)))
  have small := WhirKeyCache.stability step p q pr ctx d hq
  have col := WhirFirstCache.collision step p q
  have size := col.trans ((WhirFirstCache.smaller q).trans
    ((le_mul_of_one_le_left bot_le (by norm_num : (1 : ENNReal) ≤ 9)).trans
      (WhirKeyCache.numeric q hq)))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add small size).trans ?_))
  · intro u no
    exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' => no ⟨not_not.mp h,h'⟩
  · apply le_of_eq
    rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]

end
end FormalProof4FHE.HasteBoots.WhirHonestLogRecovery
