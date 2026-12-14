import FormalProof4FHE.HasteBoots.WhirCandidateLedger
import FormalProof4FHE.HasteBoots.LiftWhirAndGkr

/-! Arithmetic comparison for the classical Goldilocks Protocol 13 benchmark.
The operational reduction still needs coverage and per-query flip bounds for
the chosen verifier. No hiding or quantum-security claim is made here. -/

namespace FormalProof4FHE.HasteBoots.Protocol13NoPow

open LiftWhirAndGkr WhirParameters WhirPbsSoundness WhirRomSecurity WhirSoundness

def mainSchedule : WhirSchedule :=
  { round7Role0C128Schedule with queries := [122, 122, 68, 45] }

def keySchedule : WhirSchedule :=
  { step6Role2V13C128Schedule with queries := [122, 90] }

theorem schedules :
    mainSchedule.Valid ∧ keySchedule.Valid ∧
    mainSchedule.QueriesMatchStep5 122 ∧ keySchedule.QueriesMatchStep5 122 := by
  refine ⟨by unfold WhirSchedule.Valid mainSchedule round7Role0C128Schedule; decide,
    by unfold WhirSchedule.Valid keySchedule step6Role2V13C128Schedule; decide, ?_, ?_⟩
  · intro i hi
    change i < 4 at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi
    change i < 2 at hi
    rcases i with _ | _ | i <;> first | rfl | omega

/-- Same role counts and algebraic terms as the Round-7 classical ledger. -/
def error (main key : WhirSchedule) (bits : ℕ) : ℚ :=
  pbsAlgebraicPiopError goldExt4Size +
    epsMultGkrBatched 21 18 goldExt4Size +
    epsMultGkrBatched 13 9 goldExt4Size +
    (step6PowLiftWhirRbrError round7AgreementUpper main bits 186 0 16 4 goldExt4Size +
      epsTwoRoundDeepOodZk2026_3053 18 2 0 goldExt4Size +
      epsDeferredStageFold 6 goldExt4Size) +
    (step6PowMultiRootWhirRbrError round7AgreementUpper key bits 19 16 4 goldExt4Size +
      epsDeferredStageFold 6 goldExt4Size)

theorem baseline :
    error round7Role0C128Schedule step6Role2V13C128Schedule 18 =
      round7Protocol13ClassicalTotalRbrError goldExt4Size := rfl

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

/-- Compare grinding levels at the original 106-query schedules against
the same sufficient bound used for the 122-query profile. -/
theorem grinding_comparison :
    0 ≤ error mainSchedule keySchedule 0 ∧
    error mainSchedule keySchedule 0 ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) ∧
    0 ≤ error round7Role0C128Schedule step6Role2V13C128Schedule 17 ∧
    error round7Role0C128Schedule step6Role2V13C128Schedule 17 ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) ∧
    (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) <
      error round7Role0C128Schedule step6Role2V13C128Schedule 16 := by
  simp only [error, mainSchedule, keySchedule, pbsAlgebraicPiopError, epsMultGkrBatched,
    epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
    step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
    epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, epsDeferredStageFold, round7Role0C128Schedule, step6Role2V13C128Schedule,
    goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
    WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
    List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- Additional allowance for every pair of close candidates at every
scheduled sumcheck step, including a final unobserved output. -/
theorem candidate_ledgers :
    error mainSchedule keySchedule 0 + WhirCandidateLedger.extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) ∧
    error round7Role0C128Schedule step6Role2V13C128Schedule 17 + WhirCandidateLedger.extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  simp only [WhirCandidateLedger.extra, error, mainSchedule, keySchedule, pbsAlgebraicPiopError, epsMultGkrBatched,
    epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
    step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
    epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin,
    bjListSize, epsDeferredStageFold, round7Role0C128Schedule, step6Role2V13C128Schedule,
    goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
    WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
    List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  norm_num

/-- info: 'FormalProof4FHE.HasteBoots.Protocol13NoPow.candidate_ledgers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms candidate_ledgers

theorem noPow_rbr :
    0 ≤ error mainSchedule keySchedule 0 ∧
    error mainSchedule keySchedule 0 ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) :=
  ⟨grinding_comparison.1, grinding_comparison.2.1⟩

theorem pow17_work {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (error round7Role0C128Schedule step6Role2V13C128Schedule 17) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 grinding_comparison.2.2.2.1 hQ

#print axioms pow17_work

theorem noPow_work {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound (error mainSchedule keySchedule 0) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 noPow_rbr.2 hQ

open MeasureTheory InputIndexedOracle WhirZkAndMachine

/-- The same conditional ROM reduction as Round 7, applied to the no-grinding ledger. -/
theorem noPow_machine_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (flip : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, flip q)
    (hflip : ∀ q : Fin Q, (coins.prod law) (flip q) ≤
      ENNReal.ofReal (error mainSchedule keySchedule 0 : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ noPow_rbr.1 forged
    (TapeSha512Collision inputs) flip hcover
    (tape_sha512_collision_bound coins inputs hcoll_meas) hflip).trans
    (ofReal_rat_le_of_le (noPow_work hQ))

#print axioms noPow_machine_rom_128

theorem pow17_machine_rom_128 {Tape : Type} [MeasurableSpace Tape]
    (coins : Measure Tape) [IsProbabilityMeasure coins]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input)
    (hcoll_meas : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World))
    (flip : Fin Q → Set (Tape × World))
    (hcover : forged ⊆ TapeSha512Collision inputs ∪ ⋃ q : Fin Q, flip q)
    (hflip : ∀ q : Fin Q, (coins.prod law) (flip q) ≤
      ENNReal.ofReal (error round7Role0C128Schedule step6Role2V13C128Schedule 17 : ℝ)) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) := by
  apply work_128_of_ofReal_le
  exact (whir_rom_forging_measure_le coins Q _ grinding_comparison.2.2.1 forged
    (TapeSha512Collision inputs) flip hcover
    (tape_sha512_collision_bound coins inputs hcoll_meas) hflip).trans
    (ofReal_rat_le_of_le (pow17_work hQ))

#print axioms pow17_machine_rom_128

end FormalProof4FHE.HasteBoots.Protocol13NoPow
