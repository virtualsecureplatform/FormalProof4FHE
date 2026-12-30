module
public import FormalProof4FHE.HasteBoots.HayateLateMinimum

@[expose] public section
/-!
# Query events for the alternative schedules

Use the same ideal raw-byte experiments as the original profiles.
The results concern one query tape. They do not assume any new
profile bytes are accepted by the registered implementation.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryOptimum
open Protocol16VirtualAndQromSecurity WhirParameters WhirClassicalRounds LiftWhirAndGkr
open WhirNoPowQueries HayateFiatShamir NativeIndexRequest
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option exponentiation.threshold 1024

variable (p : Protocol16BlowupProfile) (lift : Bool)

def width (s : WhirSchedule) (i : Fin s.numRounds) :=
  s.roundDomainBits i - s.foldingFactors.getD i 0

def agreement (s : WhirSchedule) (i : Fin s.numRounds) :=
  round7AgreementUpper (s.roundLogInvRate i)

theorem geometry (pq : Bool) :
    let s := refined p pq lift
    ∀ i : Fin s.numRounds, width s i ≤ 64 ∧ 0 ≤ agreement s i := by
  cases p <;> cases pq <;> cases lift <;> decide +kernel

variable {X : Type} [Fintype X] [DecidableEq X] {L : LocalSig} {W : QReg → Type} {A : QReg}

theorem quantum (i : Fin (refined p true lift).numRounds)
    (I : L.Interp)
    (adv : QuantumComp L (qromBatchSpec X (RawNoPow (draws (refined p true lift) i))) W A)
    (ρ : SubState A) {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
    (agree : X → Finset (Fin (2^width (refined p true lift) i)))
    (guess : (Σ B, W B) → X) :
    success I adv ρ (fun f b => HayateQuery.bad (agreement (refined p true lift) i)
      (agree (guess b)) (f (guess b))) ≤ ENNReal.ofReal (1 / (2^134 : ℝ)) := by
  obtain ⟨fits,lo⟩ := geometry p lift true i
  exact HayateQuery.quantum_pq128 I adv ρ hq hQ qt qt' lo
    (((refined_queries p true lift).2 i).2) fits agree guess

theorem classical (i : Fin (refined p false lift).numRounds)
    (tr : NativeTranscript.Transcript)
    (good : Finset (Fin (2^width (refined p false lift) i)))
    (cap : (good.card : ℚ) / 2^width (refined p false lift) i ≤
      agreement (refined p false lift) i) :
    InputIndexedOracle.law {u | ∀ j ∈ (noPowPositions tr (width (refined p false lift) i)
        (draws (refined p false lift) i) u).mergeSort.dedup, j ∈ good.image Fin.val} ≤
      ENNReal.ofReal ((target false : ℚ) : ℝ) := by
  obtain ⟨fits,_⟩ := geometry p lift false i
  exact (HayateQuery.classical_trial tr fits good cap _).trans
    (WhirRomSecurity.ofReal_rat_le_of_le (((refined_queries p false lift).2 i).2))

end
end FormalProof4FHE.HasteBoots.HayateQueryOptimum
