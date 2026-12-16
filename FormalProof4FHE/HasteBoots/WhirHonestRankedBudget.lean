module
public import FormalProof4FHE.HasteBoots.WhirRoundLinked

@[expose] public section
/-! Numerical bounds for the modeled auxiliary query counts, jointly
with a bound on the number of distinct matching coset inputs per round. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRankedBudget
open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirRoundLinked (Targets rankedPrice ranked within sound)
open WhirRoundFold (lanesLog root)
open WhirRoundRecovery (raw rate)
open WhirForkPath (Public)
open WhirOodBinding (Auxiliary)
noncomputable section

def price (q m : ℕ) := rankedPrice q m (WhirRoundFinal.rankedRisk q 34 m)

def exactCost (m : ℕ) : ℚ :=
  let cache : ℚ := 2^46 * (2^46 * (2^46 / 2^512) : ℚ)
  let trial := fun (i : Fin 4) (t : ℕ) =>
    (m : ℚ) * (2^46 * (2^46 / 2^512) + raw (fun _ => t) i)
  let item := fun i t => (lanesLog i : ℚ) * cache + trial i t
  1 / 2^139 + ((cache + item 0 106) + (item 1 78 + (item 2 47 +
    (2^46 * (1 / 2^189) + trial 3 34 + 2 * cache))))

theorem monotone (q m : ℕ) (hq : q ≤ 2^46) : price q m ≤ price (2^46) m := by
  unfold price rankedPrice WhirRoundSampled.rankedRisk WhirRoundFinal.rankedRisk
    WhirHonestRankedQueries.price WhirRoundCertificate.cost WhirCacheAgreement.risk
  gcongr

set_option maxHeartbeats 1600000 in
set_option exponentiation.threshold 600 in
theorem numeric (q m n : ℕ) (hq : q ≤ 2^46) (ok : exactCost m ≤ 1 / 2^n) :
    price q m ≤ 1 / 2^n := by
  refine (monotone q m hq).trans ?_
  have r := (Rat.cast_le (K := ℝ)).mpr ok
  unfold exactCost raw at r
  push_cast at r
  unfold price rankedPrice WhirRoundSampled.rankedRisk WhirRoundFinal.rankedRisk
    WhirHonestRankedQueries.price WhirRoundCertificate.cost WhirCacheAgreement.risk rate
  simp only [max_eq_left (by decide : 5 * 2^16 ≤ 2^46), max_eq_left (by decide : 2^16 ≤ 2^46)]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one,
    zero_add,Nat.cast_pow,Nat.cast_ofNat] using r

set_option maxHeartbeats 1600000 in
theorem estimates : exactCost 1 ≤ 1 / 2^113 ∧ exactCost (2^33) ≤ 1 / 2^80 := by
  decide +kernel

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (pr : Digest) {n m k g : ℕ} [NeZero k]
    (aux : Auxiliary S A q g) (pub : Public n m k) (targets : Targets)

theorem single (generator : aux.last.w = root 3) (hq : q ≤ 2^46) :
    law {u | within step start q 1 u ∧ ¬ sound step start q pr aux pub targets u} ≤ 1 / 2^113 :=
  (ranked step start q pr aux pub targets generator hq 1).trans (numeric q _ _ hq estimates.1)

theorem repeated (generator : aux.last.w = root 3) (hq : q ≤ 2^46) :
    law {u | within step start q (2^33) u ∧ ¬ sound step start q pr aux pub targets u} ≤ 1 / 2^80 :=
  (ranked step start q pr aux pub targets generator hq _).trans (numeric q _ _ hq estimates.2)

theorem limited (generator : aux.last.w = root 3) (hq : q ≤ 2^33) :
    law {u | ¬ sound step start q pr aux pub targets u} ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (repeated step start q pr aux pub targets generator
    (hq.trans (by decide)))
  exact fun u h => ⟨fun t _ => (WhirHonestRankedQueries.count_le step start q t u).trans hq,h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestRankedBudget
