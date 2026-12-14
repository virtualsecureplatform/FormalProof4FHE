module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirParameters

/-- Goldilocks base field prime `p = 2^64 - 2^32 + 1`. -/
def goldilocksPrime : ℕ := 2 ^ 64 - 2 ^ 32 + 1

/-- Cubic extension field size `|GoldilocksExtension3| = p^3`. -/
def goldExt3Size : ℕ := goldilocksPrime ^ 3

/-- Quartic extension field size `|GoldilocksExtension4| = p^4`. -/
def goldExt4Size : ℕ := goldilocksPrime ^ 4

theorem goldExt3Size_ge_pow191 : 2 ^ 191 ≤ goldExt3Size := by
  unfold goldExt3Size goldilocksPrime
  norm_num

theorem goldExt4Size_ge_pow255 : 2 ^ 255 ≤ goldExt4Size := by
  unfold goldExt4Size goldilocksPrime
  norm_num

/-- Concrete WHIR folding and query schedule mirroring `pcs::whir::Parameters`. -/
structure WhirSchedule where
  /-- Total multilinear variables `m_0 = logical_vars + lane_vars`. -/
  numVars : ℕ
  /-- Initial log2 blowup `beta_0` (so initial rate is `rho_0 = 2^(-beta_0)`). -/
  logBlowup : ℕ
  /-- Per-round folding factors `[k_0, ..., k_{M-1}]`. -/
  foldingFactors : List ℕ
  /-- Per-round coset query counts `[t_0, ..., t_{M-1}]`. -/
  queries : List ℕ
  /-- Remaining variables `m_M` sent in the clear. -/
  finalVars : ℕ
  /-- Per-round log2 domain shrink `[s_0, ..., s_{M-1}]` (`|L_{i+1}| = |L_i| / 2^{s_i}`). -/
  domainShifts : List ℕ := foldingFactors.map (fun _ => 1)
deriving DecidableEq, Repr

namespace WhirSchedule

/-- Number of WHIR rounds `M`. -/
def numRounds (s : WhirSchedule) : ℕ := s.foldingFactors.length

/-- Remaining multilinear variables `m_i` at the start of round `i`. -/
def roundVars (s : WhirSchedule) (i : ℕ) : ℕ :=
  s.numVars - (s.foldingFactors.take i).sum

/-- Log2 inverse rate `beta_i` at round `i` (`beta_0 = logBlowup`, `beta_{i+1} = beta_i + k_i - s_i`). -/
def roundLogInvRate (s : WhirSchedule) (i : ℕ) : ℕ :=
  s.logBlowup + (((s.foldingFactors.zip s.domainShifts).take i).map (fun p => p.1 - p.2)).sum

/-- Log2 domain size `L_i = m_0 + beta_0 - sum_{j < i} s_j` at round `i`. -/
def roundDomainBits (s : WhirSchedule) (i : ℕ) : ℕ :=
  s.numVars + s.logBlowup - (s.domainShifts.take i).sum

/-- Structural validity matching `pcs::whir::Parameters::with_schedule`. -/
def Valid (s : WhirSchedule) : Prop :=
  0 < s.numVars ∧
  1 ≤ s.logBlowup ∧
  0 < s.foldingFactors.length ∧
  s.foldingFactors.length = s.queries.length ∧
  s.domainShifts.length = s.foldingFactors.length ∧
  s.foldingFactors.sum + s.finalVars = s.numVars ∧
  (∀ k ∈ s.foldingFactors, 1 ≤ k) ∧
  (∀ t ∈ s.queries, 1 ≤ t) ∧
  (∀ p ∈ s.foldingFactors.zip s.domainShifts, 1 ≤ p.2 ∧ p.2 ≤ p.1)

/-- Rate-scaled query count formula `t_i = ceil(t_0 * beta_0 / beta_i)` from `pcs/src/whir.rs`. -/
def scaledQuery (t0 beta0 beta : ℕ) : ℕ :=
  max 1 ((t0 * beta0 + beta - 1) / beta)

/-- Step-5/Step-6 rate-scaled query count formula with `11/10` safety margin on higher-`beta`
    rounds matching `pcs/src/whir.rs`:
    `if beta == beta0 { t0 } else { (t0 * beta0 * 11).div_ceil(beta * 10).max(1) }`. -/
def scaledQueryStep5 (t0 beta0 beta : ℕ) : ℕ :=
  if beta = beta0 then t0
  else max 1 ((t0 * beta0 * 11 + beta * 10 - 1) / (beta * 10))

/-- Check that every round's query count matches `scaledQuery`. -/
def QueriesMatchSchedule (s : WhirSchedule) (t0 : ℕ) : Prop :=
  ∀ i (hi : i < s.queries.length),
    s.queries[i] = scaledQuery t0 s.logBlowup (s.roundLogInvRate i)

/-- Check that every round's query count matches `scaledQueryStep5`. -/
def QueriesMatchStep5 (s : WhirSchedule) (t0 : ℕ) : Prop :=
  ∀ i (hi : i < s.queries.length),
    s.queries[i] = scaledQueryStep5 t0 s.logBlowup (s.roundLogInvRate i)

end WhirSchedule

/-- Role 0 (main source): `num_vars = 19, width = 4` -> `m_0 = 21`, `blowup = 8` (`beta_0 = 3`), `t_0 = 90`. -/
def goldRole0Schedule : WhirSchedule :=
  { numVars := 21
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 1]
    queries := [90, 45, 30, 23, 18]
    finalVars := 4 }

/-- Role 1 (main helper): `num_vars = 21, width = 3` -> `m_0 = 23`, `blowup = 8` (`beta_0 = 3`), `t_0 = 90`. -/
def goldRole1Schedule : WhirSchedule :=
  { numVars := 23
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 3]
    queries := [90, 45, 30, 23, 18]
    finalVars := 4 }

/-- Role 2 (final source): `num_vars = 9, width = 4` -> `m_0 = 11`, `blowup = 8` (`beta_0 = 3`), `t_0 = 90`. -/
def goldRole2Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 3
    foldingFactors := [4, 3]
    queries := [90, 45]
    finalVars := 4 }

/-- Role 3 (final helper): `num_vars = 11, width = 3` -> `m_0 = 13`, `blowup = 8` (`beta_0 = 3`), `t_0 = 90`. -/
def goldRole3Schedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 3
    foldingFactors := [4, 4, 1]
    queries := [90, 45, 30]
    finalVars := 4 }

/-- All four calibrated Goldilocks PBS WHIR role schedules. -/
def goldPbsWhirSchedules : List WhirSchedule :=
  [goldRole0Schedule, goldRole1Schedule, goldRole2Schedule, goldRole3Schedule]

theorem goldRole0_valid : goldRole0Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0Schedule
  decide

theorem goldRole1_valid : goldRole1Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1Schedule
  decide

theorem goldRole2_valid : goldRole2Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole2Schedule
  decide

theorem goldRole3_valid : goldRole3Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole3Schedule
  decide

theorem goldRole0_queries_match : goldRole0Schedule.QueriesMatchSchedule 90 := by
  intro i hi
  simp only [goldRole0Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1_queries_match : goldRole1Schedule.QueriesMatchSchedule 90 := by
  intro i hi
  simp only [goldRole1Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole2_queries_match : goldRole2Schedule.QueriesMatchSchedule 90 := by
  intro i hi
  simp only [goldRole2Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem goldRole3_queries_match : goldRole3Schedule.QueriesMatchSchedule 90 := by
  intro i hi
  simp only [goldRole3Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

/-- Blowup-8 (`beta_0 = 3`, `t_0 = 92`) full-PBS schedules with `<= 2^(-132)` per-role
    headroom so the 4-role + PIOP sum is strictly `<= 2^(-129)`. -/
def goldRole0PbsSchedule : WhirSchedule :=
  { numVars := 21
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 1]
    queries := [92, 46, 31, 23, 19]
    finalVars := 4 }

def goldRole1PbsSchedule : WhirSchedule :=
  { numVars := 23
    logBlowup := 3
    foldingFactors := [4, 4, 4, 4, 3]
    queries := [92, 46, 31, 23, 19]
    finalVars := 4 }

def goldRole2PbsSchedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 3
    foldingFactors := [4, 3]
    queries := [92, 46]
    finalVars := 4 }

def goldRole3PbsSchedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 3
    foldingFactors := [4, 4, 1]
    queries := [92, 46, 31]
    finalVars := 4 }

theorem goldRole0Pbs_queries_match : goldRole0PbsSchedule.QueriesMatchSchedule 92 := by
  intro i hi
  simp only [goldRole0PbsSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1Pbs_queries_match : goldRole1PbsSchedule.QueriesMatchSchedule 92 := by
  intro i hi
  simp only [goldRole1PbsSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole2Pbs_queries_match : goldRole2PbsSchedule.QueriesMatchSchedule 92 := by
  intro i hi
  simp only [goldRole2PbsSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem goldRole3Pbs_queries_match : goldRole3PbsSchedule.QueriesMatchSchedule 92 := by
  intro i hi
  simp only [goldRole3PbsSchedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

/-- Blowup-4 (`beta_0 = 2`, `t_0 = 146`) Role 0 (`m_0 = 21`) schedule for lower RAM & faster FFT. -/
def goldRole0Blowup4Schedule : WhirSchedule :=
  { numVars := 21
    logBlowup := 2
    foldingFactors := [4, 4, 4, 4, 1]
    queries := [146, 59, 37, 27, 21]
    finalVars := 4 }

/-- Blowup-4 (`beta_0 = 2`, `t_0 = 146`) Role 1 (`m_0 = 23`) schedule. -/
def goldRole1Blowup4Schedule : WhirSchedule :=
  { numVars := 23
    logBlowup := 2
    foldingFactors := [4, 4, 4, 4, 3]
    queries := [146, 59, 37, 27, 21]
    finalVars := 4 }

/-- Blowup-4 (`beta_0 = 2`, `t_0 = 146`) Role 2 (`m_0 = 11`) schedule. -/
def goldRole2Blowup4Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [4, 3]
    queries := [146, 59]
    finalVars := 4 }

/-- Blowup-4 (`beta_0 = 2`, `t_0 = 146`) Role 3 (`m_0 = 13`) schedule. -/
def goldRole3Blowup4Schedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 2
    foldingFactors := [4, 4, 1]
    queries := [146, 59, 37]
    finalVars := 4 }

theorem goldRole0Blowup4_valid : goldRole0Blowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0Blowup4Schedule
  decide

theorem goldRole1Blowup4_valid : goldRole1Blowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1Blowup4Schedule
  decide

theorem goldRole2Blowup4_valid : goldRole2Blowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole2Blowup4Schedule
  decide

theorem goldRole3Blowup4_valid : goldRole3Blowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole3Blowup4Schedule
  decide

theorem goldRole0Blowup4_queries_match : goldRole0Blowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole0Blowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1Blowup4_queries_match : goldRole1Blowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole1Blowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole2Blowup4_queries_match : goldRole2Blowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole2Blowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem goldRole3Blowup4_queries_match : goldRole3Blowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole3Blowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

/-- Fast Blowup-4 (`beta_0 = 2`, `t_0 = 146`, `k = 5, s = 3` -> 8x domain shrink/round)
    Role 0 (`m_0 = 21`) schedule matching `pcs::whir::Parameters::new(21, 4, 146)`. -/
def goldRole0FastBlowup4Schedule : WhirSchedule :=
  { numVars := 21
    logBlowup := 2
    foldingFactors := [5, 5, 5, 2]
    domainShifts := [3, 3, 3, 1]
    queries := [146, 73, 49, 37]
    finalVars := 4 }

/-- Fast Blowup-4 (`k = 5, s = 3`, `t_0 = 146`) Role 1 (`m_0 = 23`) schedule. -/
def goldRole1FastBlowup4Schedule : WhirSchedule :=
  { numVars := 23
    logBlowup := 2
    foldingFactors := [5, 5, 5, 4]
    domainShifts := [3, 3, 3, 2]
    queries := [146, 73, 49, 37]
    finalVars := 4 }

/-- Fast Blowup-4 (`k = 5, s = 3`, `t_0 = 146`) Role 2 (`m_0 = 11`) schedule. -/
def goldRole2FastBlowup4Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [5, 2]
    domainShifts := [3, 1]
    queries := [146, 73]
    finalVars := 4 }

/-- Fast Blowup-4 (`k = 5, s = 3`, `t_0 = 146`) Role 3 (`m_0 = 13`) schedule. -/
def goldRole3FastBlowup4Schedule : WhirSchedule :=
  { numVars := 13
    logBlowup := 2
    foldingFactors := [5, 4]
    domainShifts := [3, 2]
    queries := [146, 73]
    finalVars := 4 }

theorem goldRole0FastBlowup4_valid : goldRole0FastBlowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole0FastBlowup4Schedule
  decide

theorem goldRole1FastBlowup4_valid : goldRole1FastBlowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole1FastBlowup4Schedule
  decide

theorem goldRole2FastBlowup4_valid : goldRole2FastBlowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole2FastBlowup4Schedule
  decide

theorem goldRole3FastBlowup4_valid : goldRole3FastBlowup4Schedule.Valid := by
  unfold WhirSchedule.Valid goldRole3FastBlowup4Schedule
  decide

theorem goldRole0FastBlowup4_queries_match :
    goldRole0FastBlowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole0FastBlowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole1FastBlowup4_queries_match :
    goldRole1FastBlowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole1FastBlowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem goldRole2FastBlowup4_queries_match :
    goldRole2FastBlowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole2FastBlowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem goldRole3FastBlowup4_queries_match :
    goldRole3FastBlowup4Schedule.QueriesMatchSchedule 146 := by
  intro i hi
  simp only [goldRole3FastBlowup4Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

/-! ### Step-6 `lift_vars = 3` (`m_0 = 18`, `186` rows), `fv = 6`, and Batched 4-Root Aux ZK-WHIR Schedules -/

/-- Step-6 Role-0 Classical-128 LiftWHIR schedule (`lift_vars = 3`, `m_0 = 18`, `k = [2, 4, 4, 2]`,
    `s = [1, 2, 2, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 3, 5, 7]`). -/
def step6Role0C128Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [2, 4, 4, 2]
    domainShifts := [1, 2, 2, 1]
    queries := [106, 78, 47, 34]
    finalVars := 6 }

/-- Step-6 Role-2 Protocol-13 Classical-128 Plain WHIR schedule (`m_0 = 11`, `k = [2, 3]`,
    `s = [1, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 3]`). -/
def step6Role2V13C128Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [2, 3]
    domainShifts := [1, 1]
    queries := [106, 78]
    finalVars := 6 }

/-- Step-6 Role-2 Protocol-14 ZK Classical-128 schedule (`m_pad = 12`, `k = [2, 3, 1]`,
    `s = [1, 1, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 3, 5]`). -/
def step6Role2V14C128Schedule : WhirSchedule :=
  { numVars := 12
    logBlowup := 2
    foldingFactors := [2, 3, 1]
    domainShifts := [1, 1, 1]
    queries := [106, 78, 47]
    finalVars := 6 }

/-- Step-6 Batched 4-Root Aux ZK-WHIR Classical-128 schedule (`m_pad = 16`, `k = [2, 3, 3, 2]`,
    `s = [1, 1, 1, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 3, 5, 7]`). -/
def step6Aux4C128Schedule : WhirSchedule :=
  { numVars := 16
    logBlowup := 2
    foldingFactors := [2, 3, 3, 2]
    domainShifts := [1, 1, 1, 1]
    queries := [106, 78, 47, 34]
    finalVars := 6 }

/-- Step-6 Role-0 PQ-128 LiftWHIR schedule (`lift_vars = 3`, `m_0 = 18`, `k = [2, 4, 4, 2]`,
    `s = [1, 2, 2, 1]`, `fv = 6`, `t_0 = 244, pow = 20` -> `10` QROM bits). -/
def step6Role0PQ128Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [2, 4, 4, 2]
    domainShifts := [1, 2, 2, 1]
    queries := [244, 179, 108, 77]
    finalVars := 6 }

/-- Step-6 Role-2 Protocol-13 PQ-128 Plain WHIR schedule (`m_0 = 11`, `k = [2, 3]`,
    `s = [1, 1]`, `fv = 6`, `t_0 = 244, pow = 20`). -/
def step6Role2V13PQ128Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [2, 3]
    domainShifts := [1, 1]
    queries := [244, 179]
    finalVars := 6 }

/-- Step-6 Role-2 Protocol-14 ZK PQ-128 schedule (`m_pad = 12`, `k = [2, 3, 1]`,
    `s = [1, 1, 1]`, `fv = 6`, `t_0 = 244, pow = 20`). -/
def step6Role2V14PQ128Schedule : WhirSchedule :=
  { numVars := 12
    logBlowup := 2
    foldingFactors := [2, 3, 1]
    domainShifts := [1, 1, 1]
    queries := [244, 179, 108]
    finalVars := 6 }

/-- Step-6 Batched 4-Root Aux ZK-WHIR PQ-128 schedule (`m_pad = 16`, `k = [2, 3, 3, 2]`,
    `s = [1, 1, 1, 1]`, `fv = 6`, `t_0 = 244, pow = 20`). -/
def step6Aux4PQ128Schedule : WhirSchedule :=
  { numVars := 16
    logBlowup := 2
    foldingFactors := [2, 3, 3, 2]
    domainShifts := [1, 1, 1, 1]
    queries := [244, 179, 108, 77]
    finalVars := 6 }

theorem step6Role0C128_valid : step6Role0C128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role0C128Schedule; decide

theorem step6Role2V13C128_valid : step6Role2V13C128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role2V13C128Schedule; decide

theorem step6Role2V14C128_valid : step6Role2V14C128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role2V14C128Schedule; decide

theorem step6Aux4C128_valid : step6Aux4C128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Aux4C128Schedule; decide

theorem step6Role0PQ128_valid : step6Role0PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role0PQ128Schedule; decide

theorem step6Role2V13PQ128_valid : step6Role2V13PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role2V13PQ128Schedule; decide

theorem step6Role2V14PQ128_valid : step6Role2V14PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Role2V14PQ128Schedule; decide

theorem step6Aux4PQ128_valid : step6Aux4PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid step6Aux4PQ128Schedule; decide

theorem step6Role0C128_queries_match : step6Role0C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [step6Role0C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem step6Role2V13C128_queries_match : step6Role2V13C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [step6Role2V13C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem step6Role2V14C128_queries_match : step6Role2V14C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [step6Role2V14C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem step6Aux4C128_queries_match : step6Aux4C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [step6Aux4C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem step6Role0PQ128_queries_match : step6Role0PQ128Schedule.QueriesMatchStep5 244 := by
  intro i hi
  simp only [step6Role0PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem step6Role2V13PQ128_queries_match : step6Role2V13PQ128Schedule.QueriesMatchStep5 244 := by
  intro i hi
  simp only [step6Role2V13PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | i <;> first | rfl | omega

theorem step6Role2V14PQ128_queries_match : step6Role2V14PQ128Schedule.QueriesMatchStep5 244 := by
  intro i hi
  simp only [step6Role2V14PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | i <;> first | rfl | omega

theorem step6Aux4PQ128_queries_match : step6Aux4PQ128Schedule.QueriesMatchStep5 244 := by
  intro i hi
  simp only [step6Aux4PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

/-! ### Round-7 Compact `k_0 = 1` Role-0 LiftWHIR & `m_pad = 15` C128 Aux4 Schedules -/

/-- Round-7 Role-0 Classical-128 LiftWHIR schedule (`lift_vars = 3`, `m_0 = 18`, `k = [1, 4, 4, 3]`,
    `s = [1, 2, 2, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 2, 4, 6]`,
    halving `column_values` and VEIL `zk_tail_len` to `228`). -/
def round7Role0C128Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [1, 4, 4, 3]
    domainShifts := [1, 2, 2, 1]
    queries := [106, 106, 59, 39]
    finalVars := 6 }

/-- Round-7 Role-0 PQ-128 LiftWHIR schedule (`lift_vars = 3`, `m_0 = 18`, `k = [1, 4, 4, 3]`,
    `s = [1, 2, 2, 1]`, `fv = 6`, `t_0 = 244, pow = 20`, `betas = [2, 2, 4, 6]`,
    halving `column_values` and VEIL `zk_tail_len` to `504`). -/
def round7Role0PQ128Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [1, 4, 4, 3]
    domainShifts := [1, 2, 2, 1]
    queries := [244, 244, 135, 90]
    finalVars := 6 }

/-- Round-7 Batched 4-Root Aux ZK-WHIR Classical-128 schedule (`m_pad = 15`, `k = [2, 3, 3, 1]`,
    `s = [1, 1, 1, 1]`, `fv = 6`, `t_0 = 106, pow = 18`, `betas = [2, 3, 5, 7]`). -/
def round7Aux4M15C128Schedule : WhirSchedule :=
  { numVars := 15
    logBlowup := 2
    foldingFactors := [2, 3, 3, 1]
    domainShifts := [1, 1, 1, 1]
    queries := [106, 78, 47, 34]
    finalVars := 6 }

theorem round7Role0C128_valid : round7Role0C128Schedule.Valid := by
  unfold WhirSchedule.Valid round7Role0C128Schedule; decide

theorem round7Role0PQ128_valid : round7Role0PQ128Schedule.Valid := by
  unfold WhirSchedule.Valid round7Role0PQ128Schedule; decide

theorem round7Aux4M15C128_valid : round7Aux4M15C128Schedule.Valid := by
  unfold WhirSchedule.Valid round7Aux4M15C128Schedule; decide

theorem round7Role0C128_queries_match : round7Role0C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [round7Role0C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem round7Role0PQ128_queries_match : round7Role0PQ128Schedule.QueriesMatchStep5 244 := by
  intro i hi
  simp only [round7Role0PQ128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

theorem round7Aux4M15C128_queries_match : round7Aux4M15C128Schedule.QueriesMatchStep5 106 := by
  intro i hi
  simp only [round7Aux4M15C128Schedule, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | i <;> first | rfl | omega

end FormalProof4FHE.HasteBoots.WhirParameters
