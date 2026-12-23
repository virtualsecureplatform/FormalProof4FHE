module
public import FormalProof4FHE.HasteBoots.WhirClassicalRounds
public import FormalProof4FHE.HasteBoots.WhirProofRounds
public import FormalProof4FHE.HasteBoots.WhirCausalTrial

@[expose] public section

/-! Exact No-PoW (`pow_bits = 0`) WHIR coset-query transcript semantics and adaptive
shared-SHAKE256/SHA-512 first-exposure probability bounds.

When `pow_bits = 0` (`HasteBoots/pcs/src/whir.rs:verify_pow` + `sample_indices`):
1. `verify_pow` checks `nonce == 0` and performs ZERO transcript operations
   (no `"WHIR PoW seed v1"` squeeze, no `"WHIR-POW-v2"` hash, no `"WHIR PoW nonce v1"` absorb).
2. `sample_indices` squeezes `t * 8` bytes directly from the current transcript under
   `"WHIR coset queries v1"`.
3. Consequently, adaptive multi-step soundness on the shared SHAKE256/SHA-512 oracle
   requires NO 51-byte coordinate shift (`WhirSharedShake.shift`) and incurs ZERO
   32-byte PoW seed-prefix collision loss (`WhirSeedPrefix`, eliminating `q^2 / 2^256`). -/

namespace FormalProof4FHE.HasteBoots.WhirNoPowQueries

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeIndexRequest (typedDraws)
open NativeAtomicIndexLaw (splitBlock splitBlock_snd)
open OracleHistoryCharge ObservationReplay
open WhirParameters LiftWhirAndGkr WhirInterpolation WhirLine Polynomial
open WhirJointQueries (Nonce Log whole whole_fraction unique_iff)
open WhirClassicalRounds (Certificate Round Dimensions layout agrees
  main13 key13 factor indexBits draws)
open WhirSharedMachine (seen history)
open WhirMerkleCache (past)

noncomputable section

/-! ### 1. Exact No-PoW (`pow_bits = 0`) Verifier Transcript & Coset Draw -/

/-- Exact transcript byte string queried by `sample_indices` when `pow_bits = 0`. -/
def noPowQueryInput (tr : Transcript) (t : ℕ) : Input :=
  requestInput tr (utf8 "WHIR coset queries v1") (t * 8)

/-- Exact ordered coset positions drawn by `sample_indices` when `pow_bits = 0`. -/
def noPowPositions (tr : Transcript) (bits t : ℕ) (w : World) : List ℕ :=
  NativeIndexRequest.ordered (2 ^ bits) t
    (challengeBytes w tr (utf8 "WHIR coset queries v1") (t * 8)).run.1.1

/-- Verifier check for a No-PoW WHIR round (`pow_bits = 0`): enforces `nonce.val = 0`
    with zero seed/nonce transcript frames, then squeezes `num * 8` query bytes directly. -/
def drawNoPow (tr : Transcript) (nonce : Nonce) (bits num : ℕ) :
    WhirForkExecution.Check (List ℕ × Transcript) :=
  WhirProofProgram.ensure (nonce.val = 0)
    (WhirForkExecution.next
      (WhirProofRounds.request
        (NativeTranscriptProgram.challengeBytes tr (utf8 "WHIR coset queries v1") (num * 8)))
      fun x => .pure (some (NativeIndexRequest.ordered (2 ^ bits) num x.1, x.2)))

theorem drawnNoPow {w : World} {log : List Observation}
    {tr : Transcript} {nonce : Nonce} {bits num : ℕ} {out : List ℕ × Transcript}
    (ok : WhirForkExecution.Passed w log (drawNoPow tr nonce bits num) out) :
    nonce.val = 0 ∧
    out.1 = noPowPositions tr bits num w ∧
    out.2 = (challengeBytes w tr (utf8 "WHIR coset queries v1") (num * 8)).run.1.2 := by
  obtain ⟨hz, rest⟩ := WhirProofProgram.ensured w ok
  obtain ⟨x, hx, ret⟩ := WhirForkExecution.split rest
  have hout := WhirForkExecution.returned ret
  have hdata : (challengeBytes w tr (utf8 "WHIR coset queries v1") (num * 8)).run.1 = x :=
    WhirProofRounds.result hx
  subst out x
  exact ⟨hz, rfl, rfl⟩

/-! ### 2. Direct Coordinate Uniformity & Counting Without Seed/Hash Routing -/

abbrev RawNoPow (t : ℕ) := Fin (t * 8) → Byte

def coordNoPow (query : Input) (t : ℕ) (j : Fin (t * 8)) : Coordinate :=
  .inl (query, j.val)

theorem coordNoPow_injective (query : Input) (t : ℕ) :
    Function.Injective (coordNoPow query t) := by
  intro a b h
  simp only [coordNoPow, Sum.inl.injEq, Prod.mk.injEq] at h
  exact Fin.ext h.2

def observeNoPow (query : Input) (t : ℕ) (w : World) : RawNoPow t :=
  fun j => w (coordNoPow query t j)

theorem measurable_observeNoPow (query : Input) (t : ℕ) :
    Measurable (observeNoPow query t) :=
  Measurable.of_eval fun j => measurable_pi_apply (coordNoPow query t j)

theorem noPowPositions_eq (tr : Transcript) (bits t : ℕ) (w : World) :
    noPowPositions tr bits t w =
      (List.ofFn (typedDraws bits t (observeNoPow (noPowQueryInput tr t) t w))).map Fin.val := by
  change NativeIndexRequest.ordered _ _
      (List.ofFn (InputIndexedOracle.block w (noPowQueryInput tr t) 0 (t * 8))) = _
  rw [NativeIndexRequest.ordered_ofFn]
  have heq : InputIndexedOracle.block w (noPowQueryInput tr t) 0 (t * 8) =
      observeNoPow (noPowQueryInput tr t) t w := by
    funext j
    simp [InputIndexedOracle.block, InputIndexedOracle.shake, observeNoPow, coordNoPow]
  rw [heq]

def successNoPow {bits t : ℕ} (allowed : Finset (Fin (2 ^ bits))) (a : RawNoPow t) : Prop :=
  ∀ j, typedDraws bits t a j ∈ allowed

theorem countNoPow {bits t : ℕ} (fits : bits ≤ 64) (allowed : Finset (Fin (2 ^ bits)))
    (hits : Finset (RawNoPow t)) (ok : ∀ a ∈ hits, successNoPow allowed a) :
    hits.card ≤ (2 ^ (64 - bits)) ^ t * allowed.card ^ t := by
  classical
  let pack : ↥hits → (Fin t → Fin (2 ^ (64 - bits))) × (Fin t → ↥allowed) :=
    fun a => ((splitBlock bits t fits a.val).1,
      fun j => ⟨typedDraws bits t a.val j, ok a.val a.property j⟩)
  have hinj : Function.Injective pack := by
    intro a b he
    apply Subtype.ext
    apply (splitBlock bits t fits).injective
    have h1 : (splitBlock bits t fits a.val).1 = (splitBlock bits t fits b.val).1 :=
      congrArg (fun p : (Fin t → Fin (2 ^ (64 - bits))) × (Fin t → ↥allowed) => p.1) he
    apply Prod.ext h1
    rw [splitBlock_snd, splitBlock_snd]
    funext j
    exact congrArg Subtype.val
      (congrFun (congrArg (fun p : (Fin t → Fin (2 ^ (64 - bits))) × (Fin t → ↥allowed) => p.2) he) j)
  have h := Fintype.card_le_of_injective pack hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using h

theorem uniformNoPow (query : Input) (t : ℕ) (event : Set (RawNoPow t)) :
    law (observeNoPow query t ⁻¹' event) =
      ((event.toFinite.toFinset.card : ℕ) : ENNReal) / (256 ^ (t * 8) : ℕ) := by
  have hm := (Set.to_countable event).measurableSet
  rw [← Measure.map_apply (measurable_observeNoPow query t) hm]
  unfold observeNoPow
  rw [finite_coordinates_uniform _ (coordNoPow_injective query t), uniformOn,
    cond_apply MeasurableSet.univ, Set.univ_inter, Measure.count_apply_finite _ event.toFinite,
    Measure.count_apply_finite _ (Set.toFinite _)]
  rw [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun]
  simp only [Byte, Fintype.card_fin, div_eq_mul_inv, mul_comm]

/-- Single-trial No-PoW coset agreement budget `(allowed / 2^bits)^t`. -/
def noPowBudget (t bits allowed : ℕ) : ℚ :=
  ((allowed : ℚ) / 2 ^ bits) ^ t

theorem noPowBudget_nonneg (t bits allowed : ℕ) : 0 ≤ noPowBudget t bits allowed := by
  unfold noPowBudget
  positivity

theorem noPowBudget_eq_joint_budget (t bits allowed : ℕ) :
    noPowBudget t bits allowed = WhirJointQueries.budget (2 ^ 24) t bits allowed := by
  unfold noPowBudget WhirJointQueries.budget
  norm_num

theorem ratioNoPow {bits : ℕ} (fits : bits ≤ 64) (t n : ℕ) :
    (((2 ^ (64 - bits)) ^ t * n ^ t : ℕ) : ℚ) / ((256 ^ (t * 8) : ℕ) : ℚ) =
      noPowBudget t bits n := by
  push_cast
  unfold noPowBudget
  have he : (256 : ℚ) ^ (t * 8) = (2 ^ (64 - bits)) ^ t * (2 ^ bits) ^ t := by
    rw [← mul_pow, ← pow_add (2 : ℚ) (64 - bits) bits, Nat.sub_add_cancel fits,
      show (2 : ℚ) ^ 64 = 256 ^ 8 by norm_num, ← pow_mul, Nat.mul_comm 8 t]
  rw [he, div_pow]
  field_simp

theorem single_trial_noPow (query : Input) {bits : ℕ} (t : ℕ) (fits : bits ≤ 64)
    (allowed : Finset (Fin (2 ^ bits))) :
    law {w | successNoPow allowed (observeNoPow query t w)} ≤
      ENNReal.ofReal (noPowBudget t bits allowed.card : ℝ) := by
  let event := {a : RawNoPow t | successNoPow allowed a}
  have hc := countNoPow fits allowed event.toFinite.toFinset
    (fun _ ha => (Set.Finite.mem_toFinset event.toFinite).mp ha)
  change law (observeNoPow query t ⁻¹' event) ≤ _
  rw [uniformNoPow, ← ratioNoPow fits, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hc) _

/-! ### 3. Conditional Posterior & Adaptive First-Exposure Shared-SHAKE Bound -/

theorem fresh_noPow (query : Input) {bits : ℕ} (t : ℕ) (fits : bits ≤ 64)
    (allowed : Finset (Fin (2 ^ bits))) (seenCoords : Finset Coordinate) (w : World)
    (unused : ∀ j, coordNoPow query t j ∉ seenCoords) :
    law (assignment seenCoords w ∩ {v | successNoPow allowed (observeNoPow query t v)}) ≤
      law (assignment seenCoords w) * ENNReal.ofReal (noPowBudget t bits allowed.card : ℝ) := by
  have hpost :
      law (assignment seenCoords w ∩ {v | successNoPow allowed (observeNoPow query t v)}) =
      law (assignment seenCoords w) *
        law {v | successNoPow allowed
          (observeNoPow query t (OraclePosterior.override seenCoords w v))} := by
    apply OraclePosterior.assignment_event
    exact ((Set.to_countable {a : RawNoPow t | successNoPow allowed a}).measurableSet).preimage
      (measurable_observeNoPow query t)
  have heq (v : World) :
      observeNoPow query t (OraclePosterior.override seenCoords w v) = observeNoPow query t v := by
    funext j
    exact OraclePosterior.override_unseen _ _ _ _ (unused j)
  rw [hpost]
  simp only [heq]
  exact mul_le_mul_of_nonneg_left (single_trial_noPow query t fits allowed) bot_le

/-- Adaptive single-checkpoint bound on a replayable history: both the query key and the
    agreement set may depend arbitrarily on the entire prior observation log. -/
theorem adaptive_noPow {A : Type} {pastExec : World → Execution A} (replay : Replayable pastExec)
    (query : Log A → Input) {bits : ℕ} (t : ℕ) (fits : bits ≤ 64)
    (allowed : Log A → Finset (Fin (2 ^ bits))) (n : ℕ)
    (cap : ∀ w, (allowed (pastExec w).run).card ≤ n) :
    law {w | (∀ j, coordNoPow (query (pastExec w).run) t j ∉ footprint (pastExec w).run.2) ∧
      successNoPow (allowed (pastExec w).run) (observeNoPow (query (pastExec w).run) t w)} ≤
      ENNReal.ofReal (noPowBudget t bits n : ℝ) := by
  let _inst := histories_countable replay
  let e := {w | (∀ j, coordNoPow (query (pastExec w).run) t j ∉ footprint (pastExec w).run.2) ∧
      successNoPow (allowed (pastExec w).run) (observeNoPow (query (pastExec w).run) t w)}
  let b := ENNReal.ofReal (noPowBudget t bits n : ℝ)
  have localBound (h : Histories pastExec) :
      law (fiber pastExec h ∩ e) ≤ law (fiber pastExec h) * b := by
    obtain ⟨_, w, rfl⟩ := h
    unfold fiber
    rw [fiber_eq_assignment replay w]
    by_cases hu : ∀ j, coordNoPow (query (pastExec w).run) t j ∉ footprint (pastExec w).run.2
    · refine (measure_mono ?_).trans ((fresh_noPow _ t fits (allowed (pastExec w).run) _ w hu).trans ?_)
      · rintro v ⟨ha, hv⟩
        have same := replay_of_same replay w v ha
        exact ⟨ha, by simpa only [same, Set.mem_ofPred_eq] using hv.2⟩
      · apply mul_le_mul_of_nonneg_left _ bot_le
        apply WhirRomSecurity.ofReal_rat_le_of_le
        unfold noPowBudget
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap w)) (by positivity)) _
    · have hempty : assignment (footprint (pastExec w).run.2) w ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨ha, hv⟩
        exact hu (by simpa only [replay_of_same replay w v ha] using hv.1)
      rw [hempty, measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber pastExec h ∩ e) := by
      rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber pastExec h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber pastExec h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint pastExec)
        (OracleHistoryCharge.fiber_measurable replay), fibers_cover, measure_univ, one_mul]

/-- Multi-step adaptive first-exposure bound on the shared SHAKE256/SHA-512 oracle machine
    (including full Merkle-cache completions `WhirMerkleCache.past`), with ZERO `WhirSeedPrefix`
    collision term. -/
theorem machine_first_exposure_noPow {S R : Type}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {bits : ℕ} (t : ℕ) (fits : bits ≤ 64)
    (trAt : ℕ → Log (S ⊕ R) → Transcript)
    (allowed : ℕ → Log (S ⊕ R) → Finset (Fin (2 ^ bits))) (n : ℕ)
    (cap : ∀ i log, (allowed i log).card ≤ n) :
    law (⋃ i : Fin q, {u |
      let log := (past step start i.val u).run
      let tr := trAt i.val log
      seen step (noPowQueryInput tr t) i.val start u = false ∧
      ∀ j ∈ (noPowPositions tr bits t u).mergeSort.dedup,
        j ∈ (allowed i.val log).image Fin.val}) ≤
      (q : ENNReal) * ENNReal.ofReal (noPowBudget t bits n : ℝ) := by
  refine (measure_iUnion_fintype_le law _).trans ?_
  have stepBound (i : Fin q) :
      law {u |
        let log := (past step start i.val u).run
        let tr := trAt i.val log
        seen step (noPowQueryInput tr t) i.val start u = false ∧
        ∀ j ∈ (noPowPositions tr bits t u).mergeSort.dedup,
          j ∈ (allowed i.val log).image Fin.val} ≤
        ENNReal.ofReal (noPowBudget t bits n : ℝ) := by
    refine (measure_mono ?_).trans
      (adaptive_noPow (WhirMerkleCache.replay step start i.val)
        (fun log => noPowQueryInput (trAt i.val log) t) t fits
        (allowed i.val) n (fun w => cap i.val _))
    rintro u ⟨hfree, hpos⟩
    rw [unique_iff, noPowPositions_eq] at hpos
    refine ⟨?_, ?_⟩
    · intro j
      exact WhirCausalTrial.unseen step start i.val _ hfree j.val
    · intro j
      have mem := hpos _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp mem
      exact (Fin.ext he : a = _) ▸ ha
  simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => stepBound i)

/-! ### 4. Protocol-13 No-PoW (`t_0 = 122, pow_bits = 0`) Schedules & Beyond-Johnson Certificates -/

/-- Standalone Protocol-13 No-PoW (`pow_bits = 0`) Role-0 LiftWHIR schedule:
    `m = 18, blowup = 4, folding = [2, 4, 4, 2], queries = [122, 122, 68, 45]` (`357` total cosets). -/
def mainNoPowSchedule : WhirSchedule :=
  { round7Role0C128Schedule with queries := [122, 122, 68, 45] }

/-- Standalone Protocol-13 No-PoW (`pow_bits = 0`) Role-2 Key-Switch WHIR schedule:
    `m = 11, blowup = 4, folding = [2, 3], queries = [122, 90]` (`212` total cosets). -/
def keyNoPowSchedule : WhirSchedule :=
  { step6Role2V13C128Schedule with queries := [122, 90] }

theorem noPow_schedules_valid :
    mainNoPowSchedule.Valid ∧ keyNoPowSchedule.Valid ∧
    Dimensions mainNoPowSchedule ∧ Dimensions keyNoPowSchedule ∧
    mainNoPowSchedule.queries.sum = 357 ∧ keyNoPowSchedule.queries.sum = 212 := by
  refine ⟨by unfold WhirSchedule.Valid mainNoPowSchedule round7Role0C128Schedule; decide,
    by unfold WhirSchedule.Valid keyNoPowSchedule step6Role2V13C128Schedule; decide,
    by unfold Dimensions mainNoPowSchedule round7Role0C128Schedule; decide +kernel,
    by unfold Dimensions keyNoPowSchedule step6Role2V13C128Schedule; decide +kernel,
    by unfold mainNoPowSchedule; decide,
    by unfold keyNoPowSchedule; decide⟩

/-- The Beyond-Johnson proximity certificates for `[122, 122, 68, 45]` and `[122, 90]`
    depend only on domain/rate geometry, which matches Round-7 Protocol 13 identically. -/
def main13NoPow (i : Fin mainNoPowSchedule.numRounds) :
    Round mainNoPowSchedule 0 i.val :=
  main13 ⟨i.val, i.isLt⟩

def key13NoPow (i : Fin keyNoPowSchedule.numRounds) :
    Round keyNoPowSchedule 0 i.val :=
  key13 ⟨i.val, i.isLt⟩

/-- Adaptive `q`-step Beyond-Johnson outside-interpolant coset bound on the shared SHAKE256
    oracle for any No-PoW (`pow_bits = 0`) WHIR round: eliminates the `2^18` PoW factor in
    exchange for the calibrated No-PoW query counts `[122, 122, 68, 45]` / `[122, 90]`, with
    ZERO PoW seed-collision overhead. -/
theorem outside_search_noPow {F : Type} [Field F] [DecidableEq F]
    {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (sched : WhirSchedule) (valid : Dimensions sched) (i : Fin sched.numRounds)
    (tail : ℕ) (cert : Round sched tail i.val)
    (xs : Fin (2 ^ sched.roundDomainBits i) → F)
    (ys : Fin (2 ^ sched.roundDomainBits i) → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ 1) :
    let k := 2 ^ sched.roundVars i + if i.val = 0 then tail else 0
    let agr := round7AgreementUpper (sched.roundLogInvRate i)
    ∃ c : VectorP F (k - 1) cert.A cert.m cert.B cert.J,
      (∀ j, Weight j.1.val cert.Z (c j)) ∧
      ∀ z : F, (fun j => (c j).eval z) ≠ 0 ∧
      ∀ p : F[X], p.natDegree < k →
        specialize (fun j => (c j).eval z) 1 p ≠ 0 →
        ∀ (q : ℕ) (trAt : ℕ → Log (S ⊕ R) → Transcript),
        law (⋃ stepIdx : Fin q, {u |
          let tr := trAt stepIdx.val (past step start stepIdx.val u).run
          seen step (noPowQueryInput tr (draws sched i)) stepIdx.val start u = false ∧
          ∀ j ∈ (noPowPositions tr (indexBits sched i) (draws sched i) u).mergeSort.dedup,
            j ∈ (whole _ (layout sched valid i) (agrees xs ys z p)).image Fin.val}) ≤
          (q : ENNReal) * ENNReal.ofReal ((agr ^ draws sched i : ℚ) : ℝ) := by
  obtain ⟨c, weight, h⟩ := line_interpolant cert.valid cert.degree cert.positive xs ys distinct line
  refine ⟨c, weight, fun z => ⟨(h z).1, ?_⟩⟩
  intro p deg nonzero q trAt
  have hlt : (agrees xs ys z p).card < cert.A := by
    by_contra! close
    exact nonzero ((h z).2 p deg _ close (fun _ hj => (Finset.mem_filter.mp hj).2))
  let allowedSet := whole (2 ^ factor sched i) (layout sched valid i) (agrees xs ys z p)
  have hpos2n : (0 : ℚ) < (2 ^ sched.roundDomainBits i.val : ℕ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hfrac : (allowedSet.card : ℚ) / 2 ^ indexBits sched i ≤
      round7AgreementUpper (sched.roundLogInvRate i) :=
    (whole_fraction (Nat.two_pow_pos _) (layout sched valid i) (agrees xs ys z p)).trans
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) hpos2n.le).trans cert.fraction)
  refine (machine_first_exposure_noPow step start q (draws sched i) (valid i).2.1 trAt
    (fun _ _ => allowedSet) allowedSet.card (fun _ _ => le_rfl)).trans ?_
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply WhirRomSecurity.ofReal_rat_le_of_le
  unfold noPowBudget
  have hnonneg : (0 : ℚ) ≤ (allowedSet.card : ℚ) / 2 ^ indexBits sched i :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  exact pow_le_pow_left₀ hnonneg hfrac _

end

end FormalProof4FHE.HasteBoots.WhirNoPowQueries
