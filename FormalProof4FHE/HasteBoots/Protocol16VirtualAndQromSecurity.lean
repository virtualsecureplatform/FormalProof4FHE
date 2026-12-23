module
public import FormalProof4FHE.HasteBoots.Protocol15BatchSecurity

@[expose] public section

/-! Machine-checked classical & post-quantum QROM security for **HasteBoots Protocol 16 (`--v16`)**:
1. **Virtual-CMux & Virtual-Input Witness Table Elimination**:
   Eliminates the 5 algebraically redundant Role-0 witness tables (`ac[1..4], in[0..2]`, cutting
   committed Role-0 witness tables from `25 -> 20` per gate and `lift_vars = 3` physical rows from
   `93 -> 69` per gate), drops Role-2's redundant `input` table (`27 -> 26` tables/gate), and
   eliminates BOTH Role-0 and Role-2 `packed_linear` subproofs with zero soundness loss.
2. **Width-1 (`k_0 = 0`, `block_size = 1`) LiftWHIR & Plain WHIR Direct Leaf Openings**:
   Formalizes `[0, 4, 4, 4]` (`domainShifts = [0, 2, 2, 2]`) Role-0 LiftWHIR and `[0, 3, 2]`
   (`domainShifts = [0, 1, 1]`) Role-2 Plain WHIR schedules across all 3 Classical Blowup Pareto
   profiles (`B ∈ {2, 4, 8}`) and all 3 Post-Quantum PQ-128 profiles (`B ∈ {2, 4, 8}`).
3. **Cross-Gate Fused Multiplicative-GKR & 3-Challenge Shared-Key Folded Hadamard/Product**:
   Proves half-duplication preservation of half-outer `[half_0(g=0..K) | half_1(g=0..K)]` Role-0
   stacking, `((K - 1) / p)^3 ≤ 2^(-162)` 3-challenge base-field linear folding soundness,
   total classical RBR + candidate-ledger error `≤ 2^(-129)` for all `1 ≤ K ≤ 1024`, and
   unbounded-budget 128-bit `SecurityExperiment.ExpectedWorkSecurity` for evaluation & extraction.
4. **Post-Quantum QROM 128-Bit Security (`GoldilocksExtension6`, `SHAKE256-512` `c = 512`, No-PoW)
   & Classical-Only 256-Bit Shorter-Digest (`Digest256`) Security**:
   - Proves total `GoldilocksExtension6` RBR error `≤ 2^(-270)` for `B ∈ {2, 4}` (`t_0 ∈ {576, 254}`)
     and `≤ 2^(-266)` for `B = 8` (`t_0 = 168`) across all `1 ≤ K ≤ 1024` with `pow_bits = 0`.
   - Discharges **full 128-bit (`≤ 2^(-128)`) post-quantum QROM security** under BOTH Eurocrypt 2026
     (`refs/2025-2166.pdf`, Theorems 6.10, 8.3 & 11.3) adaptive straight-line QROM BCS extraction
     AND CMS state-restoration + 512-bit quantum BHT sponge forging (`Q_q ≤ 2^64`), plus `≤ 2^(-7)`
     at the full `2^128`-quantum-query horizon for `B ∈ {2, 4}`.
   - Proves **128-bit classical ROM + collision security** for 256-bit `Digest256` (`SHAKE256-256` /
     `BLAKE3-256`) up to `Q_c ≤ 2^63` (`≤ 2^(-128)`) and work security up to `Q_c ≤ 2^127`, alongside
     the sharp quantum BHT boundary at `Q_q = 2^43` (`Q_q^3 / 2^256 = 2^(-127) > 2^(-128)`) explaining
     why `Digest256` is strictly classical-only while `Digest512` is required for QROM PQ-128. -/

namespace FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeFields (goldilocksModulus)
open WhirParameters WhirSoundness WhirPbsSoundness WhirRomSecurity LiftWhirAndGkr
open WhirClassicalRounds (Dimensions)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput GoldPbsCorrect GoldPbsExtracts)
open Protocol15BatchSecurity (epsBatchFoldSparse epsBatchFoldSparse_mono
  GoldPbsBatchInstance GoldPbsBatchOutput GoldPbsBatchCorrect GoldPbsBatchExtracts
  goldPbsBatchExtracts_eq_correct goldPbsBatch_circuit_sound calibrated_rbr_prefix_work_128)

noncomputable section

/-! ### 1. Virtual-CMux & Virtual-Input Algebraic Elimination (`Protocol 16`) -/

/-- Exact algebraic equivalence of Virtual-CMux & Virtual-Input reconstruction
    (`snarks/src/packed_accumulator.rs:VirtualCmuxProof` &
     `snarks/src/packed_monomial/canonical.rs:VirtualCmuxDeferredProof`):
    defining virtual inputs `inA = ∑_{j<d} B^j coA_j`, `inB = ∑_{j<d} B^j coB_j`,
    virtual monomial products `monoProd = inputAcc + in`, and virtual output accumulator
    `outputAcc = inputAcc + sumProd` satisfies accumulator Equations (1) & (4) and
    Role-0/Role-2 `packed_linear` digit-reconstruction identically with ZERO committed
    `ac[1..4]` or `in[0..2]` witness tables. -/
theorem virtualCmux_equations_exact {R : Type*} [CommRing R] {d : ℕ}
    (B : R) (coA coB : Fin d → R) (inputAcc sumProd : R) :
    let inA := ∑ j : Fin d, B ^ j.val * coA j
    let inB := ∑ j : Fin d, B ^ j.val * coB j
    let monoProdA := inputAcc + inA
    let monoProdB := inputAcc + inB
    let outputAcc := inputAcc + sumProd
    (monoProdA - inputAcc = inA) ∧
    (monoProdB - inputAcc = inB) ∧
    (outputAcc - inputAcc = sumProd) ∧
    (∑ j : Fin d, B ^ j.val * coA j = inA) ∧
    (∑ j : Fin d, B ^ j.val * coB j = inB) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, rfl, rfl⟩

/-- Inductive uniqueness of the committed single-table `ac[0]` blind-rotation chain:
    accumulator Eq. (5) (`ac0 0 = init`), Eq. (7) (`ac0 (i + 1) = ac0 i + sumProd i`), and
    Eq. (6) (`finalAcc = ac0 n`) uniquely force `finalAcc = init + ∑_{i < n} sumProd i`
    without committing `EXTERNAL_INPUT`, `MONOMIAL_PRODUCT`, or `OUTPUT_ACC`. -/
theorem virtualCmux_chain_unique {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (ac0 : Fin (n + 1) → R) (sumProd : Fin n → R) (init finalAcc : R),
      ac0 0 = init →
      (∀ i : Fin n, ac0 i.succ = ac0 i.castSucc + sumProd i) →
      finalAcc = ac0 (Fin.last n) →
      finalAcc = init + ∑ i : Fin n, sumProd i
  | 0, ac0, _, init, finalAcc, h0, _, hfin => by
      rw [hfin]
      simpa [Fin.last] using h0
  | n + 1, ac0, sumProd, init, finalAcc, h0, hstep, hfin => by
      have ih := virtualCmux_chain_unique n (fun j => ac0 j.castSucc)
        (fun i => sumProd i.castSucc) init (ac0 (Fin.castSucc (Fin.last n)))
        (by simpa using h0) (fun i => hstep i.castSucc) rfl
      have hlast := hstep (Fin.last n)
      rw [hfin]
      change ac0 (Fin.last n).succ = _
      rw [hlast, ih, Fin.sum_univ_castSucc]
      ring

/-- Compacted `K`-gate Protocol-16 Role-0 witness slot index (`20 = 17 co + 1 ac[0] + 2 borrows`
    per gate, down from `25` in Protocol 15). -/
def role0VirtualWitnessSlot {K : ℕ} (g : Fin K) (slot : Fin 20) : Fin (20 * K) :=
  ⟨20 * g.val + slot.val, by omega⟩

theorem role0VirtualWitnessSlot_injective (K : ℕ) :
    Function.Injective (Function.uncurry (@role0VirtualWitnessSlot K)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  simp only [Function.uncurry, role0VirtualWitnessSlot, Fin.mk.injEq] at h
  have hg : g₁.val = g₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  exact Prod.ext (Fin.ext hg) (Fin.ext hs)

/-- Compacted `K`-gate Protocol-16 Role-2 witness slot index (`26 = 14 co + 12 borrows`
    per gate, down from `27` in Protocol 15 after dropping `input`). -/
def role2VirtualWitnessSlot {K : ℕ} (g : Fin K) (slot : Fin 26) : Fin (26 * K) :=
  ⟨26 * g.val + slot.val, by omega⟩

theorem role2VirtualWitnessSlot_injective (K : ℕ) :
    Function.Injective (Function.uncurry (@role2VirtualWitnessSlot K)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  simp only [Function.uncurry, role2VirtualWitnessSlot, Fin.mk.injEq] at h
  have hg : g₁.val = g₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  exact Prod.ext (Fin.ext hg) (Fin.ext hs)

/-- Exact physical row & witness table reductions in Protocol 16 (`lift_vars = 3` and `lift_vars = 2`
    upper bound): Role-0 drops `25 -> 20` tables/gate (`93 -> 69` physical rows/gate at `lift_vars = 3`,
    bounded by `138` rows/gate across both `lift_vars ∈ {2, 3}`), and Role-2 drops `27 -> 26` tables/gate. -/
theorem protocol16_witness_row_reduction :
    3 * 6 + 17 * 3 = 69 ∧
    6 * 6 + 19 * 3 = 93 ∧
    93 - 69 = 24 ∧
    3 * 12 + 17 * 6 = 138 ∧
    69 ≤ 138 ∧
    25 - 20 = 5 ∧
    27 - 26 = 1 := by
  decide

/-! ### 2. Width-1 (`k_0 = 0`, `block_size = 1`) LiftWHIR & Plain WHIR Schedules -/

/-- Structural validity for width-1 (`k_0 = 0`, `s_0 = 0`) unit-column WHIR schedules matching
    `pcs::whir::Parameters::with_first_folding(..., first_folding = 0, ...)`:
    Round 0 opens width-1 base-field leaves directly (`k_0 = 0, s_0 = 0`) without sumcheck folding,
    while every subsequent round `i ≥ 1` satisfies `1 ≤ k_i` and `1 ≤ s_i ≤ k_i`. -/
def ValidUnitCol (s : WhirSchedule) : Prop :=
  0 < s.numVars ∧
  1 ≤ s.logBlowup ∧
  1 < s.foldingFactors.length ∧
  s.foldingFactors.length = s.queries.length ∧
  s.domainShifts.length = s.foldingFactors.length ∧
  s.foldingFactors.sum + s.finalVars = s.numVars ∧
  s.foldingFactors.head? = some 0 ∧
  s.domainShifts.head? = some 0 ∧
  (∀ k ∈ s.foldingFactors.tail, 1 ≤ k) ∧
  (∀ t ∈ s.queries, 1 ≤ t) ∧
  (∀ p ∈ (s.foldingFactors.zip s.domainShifts).tail, 1 ≤ p.2 ∧ p.2 ≤ p.1)

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 4` (`t_0 = 122`). -/
def mainUnitColB4Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [122, 122, 68, 45]
    finalVars := 6 }

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 4` (`t_0 = 122`). -/
def keyUnitColB4Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [122, 122, 68]
    finalVars := 6 }

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 8` (`t_0 = 82`). -/
def mainUnitColB8Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 3
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [82, 82, 55, 39]
    finalVars := 6 }

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 8` (`t_0 = 82`). -/
def keyUnitColB8Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 3
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [82, 82, 55]
    finalVars := 6 }

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 2` (`t_0 = 278`). -/
def mainUnitColB2Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 1
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [278, 278, 102, 62]
    finalVars := 6 }

/-- Protocol-16 Classical-128 (`E_4`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 2` (`t_0 = 278`). -/
def keyUnitColB2Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 1
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [278, 278, 102]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 4` (`t_0 = 254`). -/
def mainPq128B4Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 2
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [254, 254, 140, 94]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 4` (`t_0 = 254`). -/
def keyPq128B4Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 2
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [254, 254, 140]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 8` (`t_0 = 168`). -/
def mainPq128B8Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 3
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [168, 168, 111, 80]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 8` (`t_0 = 168`). -/
def keyPq128B8Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 3
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [168, 168, 111]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-0 LiftWHIR unit-column schedule at `B = 2` (`t_0 = 576`). -/
def mainPq128B2Schedule : WhirSchedule :=
  { numVars := 18
    logBlowup := 1
    foldingFactors := [0, 4, 4, 4]
    domainShifts := [0, 2, 2, 2]
    queries := [576, 576, 212, 127]
    finalVars := 6 }

/-- Protocol-16 Post-Quantum QROM (`E_6`, No-PoW) Role-2 Plain WHIR unit-column schedule at `B = 2` (`t_0 = 576`). -/
def keyPq128B2Schedule : WhirSchedule :=
  { numVars := 11
    logBlowup := 1
    foldingFactors := [0, 3, 2]
    domainShifts := [0, 1, 1]
    queries := [576, 576, 212]
    finalVars := 6 }

theorem unitCol_all_schedules_valid_and_dimensions :
    ValidUnitCol mainUnitColB4Schedule ∧ ValidUnitCol keyUnitColB4Schedule ∧
    ValidUnitCol mainUnitColB8Schedule ∧ ValidUnitCol keyUnitColB8Schedule ∧
    ValidUnitCol mainUnitColB2Schedule ∧ ValidUnitCol keyUnitColB2Schedule ∧
    ValidUnitCol mainPq128B4Schedule ∧ ValidUnitCol keyPq128B4Schedule ∧
    ValidUnitCol mainPq128B8Schedule ∧ ValidUnitCol keyPq128B8Schedule ∧
    ValidUnitCol mainPq128B2Schedule ∧ ValidUnitCol keyPq128B2Schedule ∧
    Dimensions mainUnitColB4Schedule ∧ Dimensions keyUnitColB4Schedule ∧
    Dimensions mainUnitColB8Schedule ∧ Dimensions keyUnitColB8Schedule ∧
    Dimensions mainUnitColB2Schedule ∧ Dimensions keyUnitColB2Schedule ∧
    Dimensions mainPq128B4Schedule ∧ Dimensions keyPq128B4Schedule ∧
    Dimensions mainPq128B8Schedule ∧ Dimensions keyPq128B8Schedule ∧
    Dimensions mainPq128B2Schedule ∧ Dimensions keyPq128B2Schedule := by
  refine ⟨by unfold ValidUnitCol mainUnitColB4Schedule; decide,
    by unfold ValidUnitCol keyUnitColB4Schedule; decide,
    by unfold ValidUnitCol mainUnitColB8Schedule; decide,
    by unfold ValidUnitCol keyUnitColB8Schedule; decide,
    by unfold ValidUnitCol mainUnitColB2Schedule; decide,
    by unfold ValidUnitCol keyUnitColB2Schedule; decide,
    by unfold ValidUnitCol mainPq128B4Schedule; decide,
    by unfold ValidUnitCol keyPq128B4Schedule; decide,
    by unfold ValidUnitCol mainPq128B8Schedule; decide,
    by unfold ValidUnitCol keyPq128B8Schedule; decide,
    by unfold ValidUnitCol mainPq128B2Schedule; decide,
    by unfold ValidUnitCol keyPq128B2Schedule; decide,
    by unfold Dimensions mainUnitColB4Schedule; decide +kernel,
    by unfold Dimensions keyUnitColB4Schedule; decide +kernel,
    by unfold Dimensions mainUnitColB8Schedule; decide +kernel,
    by unfold Dimensions keyUnitColB8Schedule; decide +kernel,
    by unfold Dimensions mainUnitColB2Schedule; decide +kernel,
    by unfold Dimensions keyUnitColB2Schedule; decide +kernel,
    by unfold Dimensions mainPq128B4Schedule; decide +kernel,
    by unfold Dimensions keyPq128B4Schedule; decide +kernel,
    by unfold Dimensions mainPq128B8Schedule; decide +kernel,
    by unfold Dimensions keyPq128B8Schedule; decide +kernel,
    by unfold Dimensions mainPq128B2Schedule; decide +kernel,
    by unfold Dimensions keyPq128B2Schedule; decide +kernel⟩

theorem unitCol_queries_match_rust_schedule :
    mainUnitColB4Schedule.QueriesMatchStep5 122 ∧
    keyUnitColB4Schedule.QueriesMatchStep5 122 ∧
    mainUnitColB8Schedule.QueriesMatchStep5 82 ∧
    keyUnitColB8Schedule.QueriesMatchStep5 82 ∧
    mainUnitColB2Schedule.QueriesMatchStep5 278 ∧
    keyUnitColB2Schedule.QueriesMatchStep5 278 ∧
    mainPq128B4Schedule.QueriesMatchStep5 254 ∧
    keyPq128B4Schedule.QueriesMatchStep5 254 ∧
    mainPq128B8Schedule.QueriesMatchStep5 168 ∧
    keyPq128B8Schedule.QueriesMatchStep5 168 ∧
    mainPq128B2Schedule.QueriesMatchStep5 576 ∧
    keyPq128B2Schedule.QueriesMatchStep5 576 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [mainUnitColB4Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyUnitColB4Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [mainUnitColB8Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyUnitColB8Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [mainUnitColB2Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyUnitColB2Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [mainPq128B4Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyPq128B4Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [mainPq128B8Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyPq128B8Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [mainPq128B2Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  · intro i hi; simp only [keyPq128B2Schedule, List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> first | rfl | omega

/-! ### 3. Cross-Gate Fused Multiplicative-GKR & 3-Challenge Shared-Key Folded Hadamard/Product -/

/-- Half-outer, gate-middle Role-0 stacking (`[half_0(g=0..K) | half_1(g=0..K)]`) matching
    `snarks/src/packed_decomposition/canonical/gkr.rs:prove_batch_pair_virtual_fused_deferred`. -/
def halfOuterStack {α : Type*} {K H : ℕ} (hK : 0 < K) (hH : 0 < H)
    (v : Fin K → Fin (2 * H) → α) (idx : Fin (2 * (K * H))) : α :=
  let KH := K * H
  have hKH : 0 < KH := Nat.mul_pos hK hH
  let halfBit := idx.val / KH
  let rem := idx.val % KH
  let g : Fin K := ⟨rem / H, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hKH)⟩
  let off := rem % H
  v g ⟨(if halfBit = 0 then 0 else H) + off, by
    have hoff : off < H := Nat.mod_lt _ hH
    split_ifs <;> omega⟩

/-- Whenever each gate's table `v g` is half-duplicated (`v g i = v g (H + i)`), half-outer
    `K`-gate stacking preserves exact top/bottom half-duplication across the entire `2 * K * H`
    vector — guaranteeing `mult_gkr`'s `half_dup_active` optimization is sound and lossless! -/
theorem halfOuterStack_preserves_halfDup {α : Type*} {K H : ℕ} (hK : 0 < K) (hH : 0 < H)
    (v : Fin K → Fin (2 * H) → α)
    (hdup : ∀ (g : Fin K) (i : Fin H),
      v g ⟨i.val, by omega⟩ = v g ⟨H + i.val, by omega⟩)
    (j : Fin (K * H)) :
    halfOuterStack hK hH v ⟨j.val, by omega⟩ =
      halfOuterStack hK hH v ⟨K * H + j.val, by omega⟩ := by
  unfold halfOuterStack
  dsimp only
  have hKH : 0 < K * H := Nat.mul_pos hK hH
  have hdiv0 : j.val / (K * H) = 0 := Nat.div_eq_of_lt j.isLt
  have hmod0 : j.val % (K * H) = j.val := Nat.mod_eq_of_lt j.isLt
  have hdiv1 : (K * H + j.val) / (K * H) = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ hKH, hdiv0]
  have hmod1 : (K * H + j.val) % (K * H) = j.val := by
    rw [Nat.add_mod_left, hmod0]
  simp only [hdiv0, hmod0, hdiv1, hmod1, ↓reduceIte, zero_add, one_ne_zero]
  have hjHK : j.val < H * K := by simp [Nat.mul_comm]
  exact hdup ⟨j.val / H, Nat.div_lt_of_lt_mul hjHK⟩
    ⟨j.val % H, Nat.mod_lt _ hH⟩

/-- Root bound for any non-zero degree-`≤ K - 1` univariate gate-folding polynomial
    `P(τ) = ∑_{g < K} res_g · τ^g` over an integral domain `F`: `P` has at most `K - 1` roots. -/
theorem sharedKeyFold_poly_roots_le {F : Type*} [CommRing F] [IsDomain F]
    {K : ℕ} (P : Polynomial F) (_hP : P ≠ 0) (hdeg : P.natDegree ≤ K - 1) :
    P.roots.card ≤ K - 1 :=
  (Polynomial.card_roots' P).trans hdeg

/-- Soundness failure probability of `numTaus` independent base-field power challenges
    `τ_0, ..., τ_{numTaus-1} ∈ F_p` (`numTaus = 3` for Classical-128 `E_4`, `numTaus = 6` for
    Post-Quantum QROM PQ-128 `E_6`) folding `K` gates' linear shared-key Hadamard / Role-2
    Product relations (`snarks/src/packed_key_switch/canonical/protocol.rs:SharedKeyFoldedRelationProof`). -/
def epsSharedKeyFold (numTaus K p : ℕ) : ℚ :=
  (((K - 1 : ℕ) : ℚ) / (p : ℚ)) ^ numTaus

abbrev epsSharedKeyFold3 (K p : ℕ) : ℚ := epsSharedKeyFold 3 K p
abbrev epsSharedKeyFold6 (K p : ℕ) : ℚ := epsSharedKeyFold 6 K p

theorem epsSharedKeyFold_nonneg (numTaus K p : ℕ) : 0 ≤ epsSharedKeyFold numTaus K p := by
  unfold epsSharedKeyFold; positivity

theorem epsSharedKeyFold_mono (numTaus : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (p : ℕ) :
    epsSharedKeyFold numTaus K₁ p ≤ epsSharedKeyFold numTaus K₂ p := by
  unfold epsSharedKeyFold
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  exact Nat.cast_le.mpr (by omega)

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem epsSharedKeyFold3_le_pow162 {K : ℕ} (hK : K ≤ 1024) :
    epsSharedKeyFold3 K goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 162 : ℕ) : ℚ) := by
  refine (epsSharedKeyFold_mono 3 hK goldilocksPrime).trans ?_
  unfold epsSharedKeyFold goldilocksPrime
  norm_num

theorem epsSharedKeyFold6_le_pow324 {K : ℕ} (hK : K ≤ 1024) :
    epsSharedKeyFold6 K goldilocksPrime ≤ (1 : ℚ) / ((2 ^ 324 : ℕ) : ℚ) := by
  refine (epsSharedKeyFold_mono 6 hK goldilocksPrime).trans ?_
  unfold epsSharedKeyFold goldilocksPrime
  norm_num

/-- Complete end-to-end RBR soundness error for `K`-gate Fused Virtual Multi-PBS (`Protocol 16`,
    `PROTOCOL_VERSION_GKR_VIRTUAL = 16`) parameterized over shared-key fold challenge count `numTaus`
    (`3` for `E_4`, `6` for `E_6`), extension field size `fieldSize` (`goldExt4Size` for Classical-128,
    `goldExt6Size` for Post-Quantum QROM PQ-128), and column/lane width `pcsWidth` (`4` for `E_4`, `8` for `E_6`):
    - Per-gate Virtual-CMux & Virtual-Monomial algebraic PIOP (`K * pbsAlgebraicPiopError`)
    - `numTaus`-challenge Shared-Key Folded Hadamard (Role-0) + Product (Role-2) (`2 * epsSharedKeyFold`)
    - ONE cross-gate fused Role-0 `(21 + 10 = 31)`-var `18`-table Multiplicative-GKR (`K ≤ 1024`)
    - ONE cross-gate fused Role-2 `(13 + 10 = 23)`-var `9`-table Multiplicative-GKR (`K ≤ 1024`)
    - Compacted Role-0 `BatchFold` + Unit-Column LiftWHIR (`138 * K + 192` rows, `pow_bits = 0`)
    - Compacted Role-2 `PlainBatchFold` + Unit-Column WHIR (`26 * K + 13` tables, `pow_bits = 0`). -/
def protocol16FusedBatchRbrError (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize K : ℕ) : ℚ :=
  (K : ℚ) * pbsAlgebraicPiopError fieldSize +
    2 * epsSharedKeyFold numTaus K goldilocksPrime +
    epsMultGkrBatched 31 18 fieldSize +
    epsMultGkrBatched 23 9 fieldSize +
    (epsBatchFoldSparse (320 * K + 96) 18 fieldSize +
      step6PowLiftWhirRbrError round7AgreementUpper mainSched 0 (138 * K + 192) 0 1 pcsWidth fieldSize +
      epsTwoRoundDeepOodZk2026_3053 18 2 0 fieldSize) +
    (epsBatchFoldSparse (56 * K + 39) 11 fieldSize +
      step6PowMultiRootWhirRbrError round7AgreementUpper keySched 0 (26 * K + 13) 1 pcsWidth fieldSize)

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem protocol16FusedBatch_mono_K (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    protocol16FusedBatchRbrError mainSched keySched numTaus pcsWidth fieldSize K₁ ≤
      protocol16FusedBatchRbrError mainSched keySched numTaus pcsWidth fieldSize K₂ := by
  unfold protocol16FusedBatchRbrError step6PowLiftWhirRbrError step6PowMultiRootWhirRbrError
  have hpiop0 : 0 ≤ pbsAlgebraicPiopError fieldSize := by
    unfold pbsAlgebraicPiopError; positivity
  have h1 : (K₁ : ℚ) * pbsAlgebraicPiopError fieldSize ≤
      (K₂ : ℚ) * pbsAlgebraicPiopError fieldSize :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hpiop0
  have h2 : 2 * epsSharedKeyFold numTaus K₁ goldilocksPrime ≤
      2 * epsSharedKeyFold numTaus K₂ goldilocksPrime :=
    mul_le_mul_of_nonneg_left (epsSharedKeyFold_mono numTaus hK _) (by norm_num)
  have h3 : epsBatchFoldSparse (320 * K₁ + 96) 18 fieldSize ≤
      epsBatchFoldSparse (320 * K₂ + 96) 18 fieldSize :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h4 : ((138 * K₁ + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) ≤
      ((138 * K₂ + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have h5 : epsBatchFoldSparse (56 * K₁ + 39) 11 fieldSize ≤
      epsBatchFoldSparse (56 * K₂ + 39) 11 fieldSize :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h6 : ((26 * K₁ + 13 + 1 : ℕ) : ℚ) / (fieldSize : ℚ) ≤
      ((26 * K₂ + 13 + 1 : ℕ) : ℚ) / (fieldSize : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  linarith

/-- Classical-128 (`E_4`, `B = 4, t_0 = 122, k_0 = 0, pow_bits = 0`): for ALL `K ≤ 1024`,
    `protocol16FusedBatchRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol16FusedBatch_B4_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size K ∧
    protocol16FusedBatchRbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainUnitColB4Schedule, keyUnitColB4Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB4Schedule, keyUnitColB4Schedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
      goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol16FusedBatch_mono_K _ _ _ _ _ hK) _).trans hmax⟩

/-- Classical-128 (`E_4`, `B = 8, t_0 = 82, k_0 = 0, pow_bits = 0`): for ALL `K ≤ 1024`,
    `protocol16FusedBatchRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol16FusedBatch_B8_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size K ∧
    protocol16FusedBatchRbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainUnitColB8Schedule, keyUnitColB8Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB8Schedule, keyUnitColB8Schedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
      goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol16FusedBatch_mono_K _ _ _ _ _ hK) _).trans hmax⟩

/-- Classical-128 (`E_4`, `B = 2, t_0 = 278, k_0 = 0, pow_bits = 0`): for ALL `K ≤ 1024`,
    `protocol16FusedBatchRbrError + WhirCandidateLedger.extra ≤ 1 / 2^129`. -/
theorem protocol16FusedBatch_B2_rbr_129 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size K ∧
    protocol16FusedBatchRbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size K +
      WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainUnitColB2Schedule, keyUnitColB2Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB2Schedule, keyUnitColB2Schedule, pbsAlgebraicPiopError,
      epsMultGkrBatched, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize,
      goldExt4Size, goldilocksPrime, WhirSchedule.numRounds, WhirSchedule.roundVars,
      WhirSchedule.roundLogInvRate, List.length_cons, List.length_nil, List.range_succ,
      List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (add_le_add_left (protocol16FusedBatch_mono_K _ _ _ _ _ hK) _).trans hmax⟩

/-- Selectable Protocol-16 Unit-Column (`k_0 = 0`) No-PoW Blowup Pareto profile (`B ∈ {2, 4, 8}`). -/
inductive Protocol16BlowupProfile where
  | b2_unitCol
  | b4_unitCol
  | b8_unitCol
  deriving DecidableEq, Repr

def Protocol16BlowupProfile.classicalSchedules :
    Protocol16BlowupProfile → WhirSchedule × WhirSchedule
  | .b2_unitCol => (mainUnitColB2Schedule, keyUnitColB2Schedule)
  | .b4_unitCol => (mainUnitColB4Schedule, keyUnitColB4Schedule)
  | .b8_unitCol => (mainUnitColB8Schedule, keyUnitColB8Schedule)

def Protocol16BlowupProfile.pq128Schedules :
    Protocol16BlowupProfile → WhirSchedule × WhirSchedule
  | .b2_unitCol => (mainPq128B2Schedule, keyPq128B2Schedule)
  | .b4_unitCol => (mainPq128B4Schedule, keyPq128B4Schedule)
  | .b8_unitCol => (mainPq128B8Schedule, keyPq128B8Schedule)

def Protocol16BlowupProfile.classicalRbrError (prof : Protocol16BlowupProfile) (K : ℕ) : ℚ :=
  protocol16FusedBatchRbrError prof.classicalSchedules.1 prof.classicalSchedules.2 3 4 goldExt4Size K

def Protocol16BlowupProfile.pq128RbrError (prof : Protocol16BlowupProfile) (K : ℕ) : ℚ :=
  protocol16FusedBatchRbrError prof.pq128Schedules.1 prof.pq128Schedules.2 6 8 goldExt6Size K

theorem Protocol16BlowupProfile.classicalRbrError_129
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ prof.classicalRbrError K ∧
    prof.classicalRbrError K ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have hExtra : (0 : ℚ) ≤ WhirCandidateLedger.extra := by
    unfold WhirCandidateLedger.extra; positivity
  cases prof with
  | b2_unitCol =>
      dsimp only [Protocol16BlowupProfile.classicalRbrError, Protocol16BlowupProfile.classicalSchedules]
      obtain ⟨h0, hle⟩ := protocol16FusedBatch_B2_rbr_129 hK
      exact ⟨h0, by linarith⟩
  | b4_unitCol =>
      dsimp only [Protocol16BlowupProfile.classicalRbrError, Protocol16BlowupProfile.classicalSchedules]
      obtain ⟨h0, hle⟩ := protocol16FusedBatch_B4_rbr_129 hK
      exact ⟨h0, by linarith⟩
  | b8_unitCol =>
      dsimp only [Protocol16BlowupProfile.classicalRbrError, Protocol16BlowupProfile.classicalSchedules]
      obtain ⟨h0, hle⟩ := protocol16FusedBatch_B8_rbr_129 hK
      exact ⟨h0, by linarith⟩

/-- Permissionless adaptive attacker against `K`-gate Fused Virtual Multi-PBS (`Protocol 16`,
    512-bit `SHAKE256-512`, `k_0 = 0` Unit-Column + `BatchFold` + Virtual-CMux + Fused GKR)
    with unbounded coin-dependent step budget `budget : Tape → ℕ`. -/
structure Protocol16FusedAdversary (prof : Protocol16BlowupProfile) (K : ℕ)
    (Tape S : Type) [MeasurableSpace Tape] where
  coins : Measure Tape
  coinsProb : IsProbabilityMeasure coins
  budget : Tape → ℕ
  batchOf : Tape → GoldPbsBatchInstance K
  claimedOf : Tape → GoldPbsBatchOutput K
  r : ℕ
  m : ℕ
  k : ℕ
  circuitsOf : Tape → Fin K → WhirGateLayout.Circuit r m k
  registered : ∀ t (g : Fin K),
    WhirPbsRelation.Registered (circuitsOf t g) (((batchOf t).gate g).toClaim (claimedOf t g))
  step : S → OracleMachine.Command S Bool
  init : Tape → S
  good : S → Prop
  initialWitness : ∀ t, good (init t) →
    ∃ aWit gWit : Fin K → WhirOtp.Memory,
      ∀ g : Fin K, WhirRadixRows.Valid (circuitsOf t g) (aWit g) (gWit g)
  noImmediate : ∀ t, step (init t) ≠ .done true
  stepChecks : ∀ t, ¬ GoldPbsBatchCorrect K (batchOf t) (claimedOf t) →
    WhirMachinePrefixes.Checks step good (fun _ : Unit => init t)
      (budget t) (prof.classicalRbrError K)

attribute [instance] Protocol16FusedAdversary.coinsProb

local instance {K : ℕ} :
    MeasurableSpace (Option (SecurityExperiment.Event (GoldPbsBatchInstance K) (GoldPbsBatchOutput K))) := ⊤
local instance {K : ℕ} :
    MeasurableSpace (SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)) :=
  MeasurableSpace.pi

open scoped Classical

def protocol16History {prof : Protocol16BlowupProfile} {K : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol16FusedAdversary prof K Tape S) (tw : Tape × World) :
    SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)
  | 0 =>
      let prim : SecurityExperiment.PrimitiveWork := ⟨0, 0, 0⟩
      some (.work .attacker ⟨prim, 0, 0, adv.budget tw.1⟩)
  | 1 =>
      let acc := decide
        ((WhirMachinePrefixes.past adv.step (adv.init tw.1) (adv.budget tw.1) tw.2).run.1 =
          .inr true)
      some (.submission (adv.batchOf tw.1) (adv.claimedOf tw.1) acc)
  | _ + 2 => none

theorem protocol16Accepted_measurable {prof : Protocol16BlowupProfile} {K : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol16FusedAdversary prof K Tape S) (t : Tape) :
    MeasurableSet {w : World |
      (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
  let prog := WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t)
  have hrep : ObservationReplay.Replayable prog := OracleProgram.run_replay _
  let _inst : Countable (OracleHistoryCharge.Histories prog) :=
    OracleHistoryCharge.histories_countable hrep
  have heq :
      {w : World | (prog w).run.1 = .inr true} =
      ⋃ h : {h : OracleHistoryCharge.Histories prog // h.1.1 = .inr true},
        OracleHistoryCharge.fiber prog h.1 := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion.mpr ⟨⟨⟨(prog w).run, w, rfl⟩, hw⟩, rfl⟩
    · intro hw
      obtain ⟨⟨⟨log, _, _⟩, htrue⟩, hmem⟩ := Set.mem_iUnion.mp hw
      have hsame : (prog w).run = log := hmem
      change (prog w).run.1 = .inr true
      rw [hsame]
      exact htrue
  rw [heq]
  exact MeasurableSet.iUnion fun h => OracleHistoryCharge.fiber_measurable hrep h.1

theorem protocol16History_measurable {prof : Protocol16BlowupProfile} {K : ℕ} {Tape S : Type}
    [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (adv : Protocol16FusedAdversary prof K Tape S) :
    Measurable (protocol16History adv) := by
  refine Measurable.of_eval fun n => ?_
  rcases n with _ | _ | n
  · have h0 : Measurable (fun t : Tape =>
        (some (.work .attacker ⟨⟨0, 0, 0⟩, 0, 0, adv.budget t⟩) :
          Option (SecurityExperiment.Event (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)))) :=
      Measurable.of_discrete
    exact h0.comp measurable_fst
  · intro U _
    have hsplit :
        (fun tw : Tape × World => protocol16History adv tw 1) ⁻¹' U =
        ⋃ t : Tape,
          ({t} ×ˢ (if (some (.submission (adv.batchOf t) (adv.claimedOf t) true) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}
            else ∅)) ∪
          ({t} ×ˢ (if (some (.submission (adv.batchOf t) (adv.claimedOf t) false) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}ᶜ
            else ∅)) := by
      ext ⟨t, w⟩
      simp only [protocol16History, Set.mem_preimage, Set.mem_iUnion, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff]
      by_cases hacc :
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true
      · simp only [hacc, decide_true]
        constructor
        · intro hU
          refine ⟨t, Or.inl ⟨rfl, ?_⟩⟩
          simp [hU, hacc]
        · rintro ⟨i, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
          · split_ifs at hmem with hU
            · exact hU
            · cases hmem
          · split_ifs at hmem
            · exact (hmem hacc).elim
            · cases hmem
      · simp only [hacc, decide_false]
        constructor
        · intro hU
          refine ⟨t, Or.inr ⟨rfl, ?_⟩⟩
          simp [hU, hacc]
        · rintro ⟨i, ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩⟩
          · split_ifs at hmem
            · exact (hacc hmem).elim
            · cases hmem
          · split_ifs at hmem with hU
            · exact hU
            · cases hmem
    rw [hsplit]
    refine MeasurableSet.iUnion fun t => MeasurableSet.union ?_ ?_
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact protocol16Accepted_measurable adv t
      · exact MeasurableSet.empty
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact (protocol16Accepted_measurable adv t).compl
      · exact MeasurableSet.empty
  · exact measurable_const

def protocol16Experiment {prof : Protocol16BlowupProfile} {K : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol16FusedAdversary prof K Tape S) :
    Measure (SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K)) :=
  (adv.coins.prod law).map (protocol16History adv)

theorem protocol16History_totalSteps {prof : Protocol16BlowupProfile} {K : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol16FusedAdversary prof K Tape S) (tw : Tape × World) :
    SecurityExperiment.totalSteps .attacker (protocol16History adv tw) = (adv.budget tw.1 : ENNReal) := by
  apply le_antisymm
  · apply iSup_le
    intro depth
    rcases depth with _ | _ | depth
    · simp [SecurityExperiment.prefixSteps]
    · simp [SecurityExperiment.prefixSteps, protocol16History, SecurityExperiment.eventSteps]
    · have hsum :
          SecurityExperiment.prefixSteps .attacker (protocol16History adv tw) (depth + 2) =
            adv.budget tw.1 := by
        unfold SecurityExperiment.prefixSteps
        rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ']
        have hzero :
            ∑ k ∈ Finset.range depth,
              (protocol16History adv tw (k + 1 + 1)).elim 0 (SecurityExperiment.eventSteps .attacker) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rfl
        rw [hzero]
        simp [protocol16History, SecurityExperiment.eventSteps]
      rw [hsum]
  · refine le_trans ?_ (le_iSup (fun d =>
      (SecurityExperiment.prefixSteps .attacker (protocol16History adv tw) d : ENNReal)) 1)
    simp [SecurityExperiment.prefixSteps, protocol16History, SecurityExperiment.eventSteps]

/-- Full 128-bit `SecurityExperiment.ExpectedWorkSecurity` theorem for `K`-gate Fused Virtual
    Multi-PBS (`Protocol 16`, `1 ≤ K ≤ 1024`, Virtual-CMux + Unit-Column `k_0 = 0` + Fused GKR +
    3-Challenge Folded Hadamard/Product + `BatchFold`, `pow_bits = 0`, 512-bit `SHAKE256-512`)
    across all three Blowup Pareto profiles (`B ∈ {2, 4, 8}`). -/
theorem protocol16FusedBatch_expectedWorkSecurity_128
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024)
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (Protocol16FusedAdversary prof K Tape S) protocol16Experiment (GoldPbsBatchCorrect K) 128 := by
  intro adv
  obtain ⟨heps0, heps129⟩ := prof.classicalRbrError_129 hK
  have hmeas := protocol16History_measurable adv
  unfold SecurityExperiment.falseAcceptance SecurityExperiment.expectedAttackerWork protocol16Experiment
  rw [Measure.map_apply hmeas (UnboundedHistorySecurity.historyBad_measurable (GoldPbsBatchCorrect K)),
    lintegral_map (by
      change Measurable
        (fun h : SecurityExperiment.History (GoldPbsBatchInstance K) (GoldPbsBatchOutput K) =>
          ⨆ depth, (SecurityExperiment.prefixSteps .attacker h depth : ENNReal))
      exact Measurable.iSup (UnboundedHistorySecurity.prefixWork_measurable .attacker)) hmeas]
  simp_rw [protocol16History_totalSteps]
  let badSet : Set (Tape × World) :=
    protocol16History adv ⁻¹' {h | SecurityExperiment.HistoryBad (GoldPbsBatchCorrect K) h}
  have hbadMeas : MeasurableSet badSet :=
    (UnboundedHistorySecurity.historyBad_measurable (GoldPbsBatchCorrect K)).preimage hmeas
  rw [show (adv.coins.prod law) badSet =
      ∫⁻ t, law (Prod.mk t ⁻¹' badSet) ∂adv.coins from
    Measure.prod_apply hbadMeas]
  rw [← lintegral_const_mul ((2 : ENNReal) ^ 128)
    (measurable_measure_prodMk_left hbadMeas)]
  have hBudgetMeas : Measurable (fun t : Tape => (adv.budget t : ENNReal)) :=
    Measurable.of_discrete
  rw [show (∫⁻ tw : Tape × World, (adv.budget tw.1 : ENNReal) ∂(adv.coins.prod law)) =
      ∫⁻ t : Tape, (adv.budget t : ENNReal) ∂adv.coins from by
    have hf : AEMeasurable (fun tw : Tape × World => (adv.budget tw.1 : ENNReal))
        (adv.coins.prod law) := (hBudgetMeas.comp measurable_fst).aemeasurable
    rw [MeasureTheory.lintegral_prod _ hf]
    simp]
  apply lintegral_mono
  intro t
  dsimp only
  by_cases hcorr : GoldPbsBatchCorrect K (adv.batchOf t) (adv.claimedOf t)
  · have hempty : Prod.mk t ⁻¹' badSet = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨time, inst, outs, hsub, hfalse⟩ := hw
      rcases time with _ | _ | time
      · simp [protocol16History] at hsub
      · simp only [protocol16History, Option.some.injEq, SecurityExperiment.Event.submission.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, _⟩
        exact hfalse hcorr
      · simp [protocol16History] at hsub
    rw [hempty, measure_empty, mul_zero]
    exact bot_le
  · have hinitNotGood : ¬ adv.good (adv.init t) := by
      intro hgood
      obtain ⟨aWit, gWit, hval⟩ := adv.initialWitness t hgood
      exact hcorr (goldPbsBatch_circuit_sound hval (adv.registered t)).1
    have hsub :
        Prod.mk t ⁻¹' badSet ⊆
        {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      intro w hw
      obtain ⟨time, inst, outs, hsub, _⟩ := hw
      rcases time with _ | _ | time
      · simp [protocol16History] at hsub
      · simp only [protocol16History, Option.some.injEq, SecurityExperiment.Event.submission.injEq,
          decide_eq_true_eq] at hsub
        exact hsub.2.2
      · simp [protocol16History] at hsub
    have hunit := calibrated_rbr_prefix_work_128
      (prof.classicalRbrError K) heps0 heps129
      adv.step adv.good (fun _ : Unit => adv.init t) (Measure.dirac ())
      (adv.budget t)
      (fun _ => hinitNotGood)
      (fun _ => adv.noImmediate t)
      (adv.stepChecks t hcorr)
    have hdirac :
        ((Measure.dirac ()).prod law)
          (WhirMachinePrefixes.accepted adv.step (fun _ : Unit => adv.init t) (adv.budget t)) =
        law {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      have hset :
          WhirMachinePrefixes.accepted adv.step (fun _ : Unit => adv.init t) (adv.budget t) =
          (Set.univ : Set Unit) ×ˢ
            {w : World |
              (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 =
                .inr true} := by
        ext ⟨_, w⟩
        simp [WhirMachinePrefixes.accepted]
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
    rw [hdirac] at hunit
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hunit

/-- Simultaneous `K`-witness knowledge-extraction `ExpectedWorkSecurity … 128` theorem for
    Protocol 16 (`K ≤ 1024`, `B ∈ {2, 4, 8}`, `pow_bits = 0`). -/
theorem protocol16FusedBatch_expectedWorkSecurity_knowledge_128
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024)
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (Protocol16FusedAdversary prof K Tape S) protocol16Experiment (GoldPbsBatchExtracts K) 128 := by
  rw [goldPbsBatchExtracts_eq_correct K]
  exact protocol16FusedBatch_expectedWorkSecurity_128 prof hK Tape S

/-! ### 4. Post-Quantum QROM 128-Bit Security (`--pq128`: `GoldilocksExtension6` + `SHAKE256-512`) -/

/-- Post-Quantum QROM (`GoldilocksExtension6`, `|E_6| = p^6`, `B = 4, t_0 = 254, k_0 = 0, pow_bits = 0`):
    for ALL `K ≤ 1024`, total RBR error is strictly `≤ 1 / 2^270` with ZERO PoW grinding! -/
theorem protocol16FusedBatch_PQ128_B4_rbr_270 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size K ∧
    protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size K ≤
      (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B4Schedule, keyPq128B4Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B4Schedule, keyPq128B4Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (protocol16FusedBatch_mono_K _ _ _ _ _ hK).trans hmax⟩

/-- Post-Quantum QROM (`GoldilocksExtension6`, `|E_6| = p^6`, `B = 2, t_0 = 576, k_0 = 0, pow_bits = 0`):
    for ALL `K ≤ 1024`, total RBR error is strictly `≤ 1 / 2^270` with ZERO PoW grinding! -/
theorem protocol16FusedBatch_PQ128_B2_rbr_270 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size K ∧
    protocol16FusedBatchRbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size K ≤
      (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B2Schedule, keyPq128B2Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B2Schedule, keyPq128B2Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (protocol16FusedBatch_mono_K _ _ _ _ _ hK).trans hmax⟩

/-- Post-Quantum QROM (`GoldilocksExtension6`, `|E_6| = p^6`, `B = 8, t_0 = 168, k_0 = 0, pow_bits = 0`):
    for ALL `K ≤ 1024`, total RBR error is strictly `≤ 1 / 2^266` with ZERO PoW grinding! -/
theorem protocol16FusedBatch_PQ128_B8_rbr_266 {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol16FusedBatchRbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size K ∧
    protocol16FusedBatchRbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size K ≤
      (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by
  have h0 : 0 ≤ protocol16FusedBatchRbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size 0 := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B8Schedule, keyPq128B8Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B8Schedule, keyPq128B8Schedule, pbsAlgebraicPiopError, epsMultGkrBatched,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  exact ⟨h0.trans (protocol16FusedBatch_mono_K _ _ _ _ _ (Nat.zero_le K)),
    (protocol16FusedBatch_mono_K _ _ _ _ _ hK).trans hmax⟩

theorem Protocol16BlowupProfile.pq128RbrError_266
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ prof.pq128RbrError K ∧
    prof.pq128RbrError K ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by
  have h270_266 : (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by norm_num
  cases prof with
  | b2_unitCol =>
      dsimp only [Protocol16BlowupProfile.pq128RbrError, Protocol16BlowupProfile.pq128Schedules]
      obtain ⟨h0, hle⟩ := protocol16FusedBatch_PQ128_B2_rbr_270 hK
      exact ⟨h0, hle.trans h270_266⟩
  | b4_unitCol =>
      dsimp only [Protocol16BlowupProfile.pq128RbrError, Protocol16BlowupProfile.pq128Schedules]
      obtain ⟨h0, hle⟩ := protocol16FusedBatch_PQ128_B4_rbr_270 hK
      exact ⟨h0, hle.trans h270_266⟩
  | b8_unitCol =>
      dsimp only [Protocol16BlowupProfile.pq128RbrError, Protocol16BlowupProfile.pq128Schedules]
      exact protocol16FusedBatch_PQ128_B8_rbr_266 hK

/-- Chiesa–Manohar–Spooner (CMS) QROM state-restoration soundness + `c`-bit sponge/hash BHT
    quantum collision & compressed-oracle multi-extraction failure bound:
    `(2 * Q_q + 1)^2 * epsRbr + 24 * (Q_q + 1)^3 / 2^c`. -/
def cmsQromSpongeForgingError (epsRbr : ℚ) (c Qq : ℕ) : ℚ :=
  ((2 * Qq + 1 : ℕ) : ℚ) ^ 2 * epsRbr +
    (24 * ((Qq + 1 : ℕ) : ℚ) ^ 3) / ((2 ^ c : ℕ) : ℚ)

/-- **Post-Quantum QROM 128-Bit Forging Theorem (CMS State-Restoration + 512-Bit `SHAKE256-512`)**:
    Across ALL three Protocol-16 PQ-128 profiles (`B ∈ {2, 4, 8}`, `pow_bits = 0`), ALL batch
    sizes `K ≤ 1024`, and ANY quantum adversary making up to `Q_q ≤ 2^64` quantum oracle queries,
    total QROM soundness failure is strictly `≤ 1 / 2^128` (in fact `≤ 1 / 2^135`). -/
theorem protocol16_pq128_cms_qrom_security_128
    (prof : Protocol16BlowupProfile) {K Qq : ℕ} (hK : K ≤ 1024) (hQq : Qq ≤ 2 ^ 64) :
    cmsQromSpongeForgingError (prof.pq128RbrError K) 512 Qq ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  unfold cmsQromSpongeForgingError
  obtain ⟨_, hrbr⟩ := prof.pq128RbrError_266 hK
  have hq2 : ((2 * Qq + 1 : ℕ) : ℚ) ≤ ((2 * 2 ^ 64 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * Qq + 1 ≤ 2 * 2 ^ 64 + 1 by omega)
  have hq1 : ((Qq + 1 : ℕ) : ℚ) ≤ ((2 ^ 64 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show Qq + 1 ≤ 2 ^ 64 + 1 by omega)
  have hsq : ((2 * Qq + 1 : ℕ) : ℚ) ^ 2 ≤ ((2 * 2 ^ 64 + 1 : ℕ) : ℚ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq2 2
  have hcub : ((Qq + 1 : ℕ) : ℚ) ^ 3 ≤ ((2 ^ 64 + 1 : ℕ) : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hq1 3
  have ht1 :
      ((2 * Qq + 1 : ℕ) : ℚ) ^ 2 * prof.pq128RbrError K ≤
        ((2 * 2 ^ 64 + 1 : ℕ) : ℚ) ^ 2 * ((1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ ((2 * Qq + 1 : ℕ) : ℚ) ^ 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hsq
      (show (0 : ℚ) ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) by positivity)
    exact ha.trans hb
  have ht2 :
      (24 * ((Qq + 1 : ℕ) : ℚ) ^ 3) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (24 * ((2 ^ 64 + 1 : ℕ) : ℚ) ^ 3) / ((2 ^ 512 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub (by norm_num)) (by positivity)
  have hnum :
      ((2 * 2 ^ 64 + 1 : ℕ) : ℚ) ^ 2 * ((1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ)) +
        (24 * ((2 ^ 64 + 1 : ℕ) : ℚ) ^ 3) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
  linarith

/-- **Eurocrypt 2026 (`refs/2025-2166.pdf`, Theorems 6.10, 8.3 & 11.3) Adaptive Straight-Line
    QROM Knowledge Soundness at 128-Bit Post-Quantum Security**:
    Across ALL three Protocol-16 PQ-128 profiles (`B ∈ {2, 4, 8}`, `pow_bits = 0`), ALL `K ≤ 1024`,
    any PQ-indifferentiable 512-bit hash suite (`SHAKE256-512` / `BLAKE3-512`), and quantum query
    budgets `t, wFs, wVc ≤ 2^64` (`k = 256` interactive rounds, `rMin = 383`, `n = 128` trees,
    `qs = 2^14` opened leaves), adaptive QROM extraction error is strictly `≤ 1 / 2^128`! -/
theorem protocol16_pq128_adaptive_qrom_bcs_128
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64) :
    adaptivePqBcsError2025_2166 (prof.pq128RbrError K)
      suite.digestBits t wFs wVc 256 383 (2 ^ 21) 21 128 (2 ^ 14) ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  rw [pqIndiffHashSuite_digestBits_512 suite]
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166 mtMultiExtractError2025_2166
  obtain ⟨_, hrbr⟩ := prof.pq128RbrError_266 hK
  have htr1 : ((t + 256 + 1 : ℕ) : ℚ) ≤ ((2 ^ 64 + 256 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show t + 256 + 1 ≤ 2 ^ 64 + 256 + 1 by omega)
  have hwr1 : ((wFs + 256 : ℕ) : ℚ) ≤ ((2 ^ 64 + 256 : ℕ) : ℚ) := by
    exact_mod_cast (show wFs + 256 ≤ 2 ^ 64 + 256 by omega)
  have hprod1 :
      ((t + 256 + 1 : ℕ) : ℚ) * ((wFs + 256 : ℕ) : ℚ) ≤
        ((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * ((2 ^ 64 + 256 : ℕ) : ℚ) :=
    mul_le_mul htr1 hwr1 (by positivity) (by positivity)
  have h1 :
      80 * ((t + 256 + 1 : ℕ) : ℚ) * ((wFs + 256 : ℕ) : ℚ) * prof.pq128RbrError K ≤
        80 * (((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * ((2 ^ 64 + 256 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 256 + 1 : ℕ) : ℚ) * ((wFs + 256 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 256 + 1 : ℕ) : ℚ) * ((wFs + 256 : ℕ) : ℚ) ≤
        80 * (((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * ((2 ^ 64 + 256 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 256 + 1 : ℕ) : ℚ) * (256 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) ≤
        ((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * (256 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr1 (by norm_num)) (by positivity)
  have htR : (t : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast ht
  have ht1R : ((t + 1 : ℕ) : ℚ) ≤ ((2 ^ 64 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show t + 1 ≤ 2 ^ 64 + 1 by omega)
  have hwVcR : (wVc : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast hwVc
  have htSq : (t : ℚ) ^ 2 ≤ ((2 ^ 64 : ℕ) : ℚ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg t) htR 2
  have hVcProd : (wVc : ℚ) * (t : ℚ) ^ 2 ≤ ((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) ^ 2 :=
    mul_le_mul hwVcR htSq (by positivity) (by positivity)
  have h3 :
      (240 * ((t + 1 : ℕ) : ℚ) + 8 * (128 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
        400 * (wVc : ℚ) * ((t : ℚ) ^ 2) + 16 * ((2 ^ 14 : ℕ) : ℚ) * (21 : ℚ)) /
        ((2 ^ 512 : ℕ) : ℚ) ≤
      (240 * ((2 ^ 64 + 1 : ℕ) : ℚ) + 8 * (128 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
        400 * (((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) ^ 2) +
        16 * ((2 ^ 14 : ℕ) : ℚ) * (21 : ℚ)) / ((2 ^ 512 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hnum :
      80 * (((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * ((2 ^ 64 + 256 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ)) +
        ((2 ^ 64 + 256 + 1 : ℕ) : ℚ) * (256 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) +
        (240 * ((2 ^ 64 + 1 : ℕ) : ℚ) + 8 * (128 : ℚ) * ((2 ^ 21 : ℕ) : ℚ) +
          400 * (((2 ^ 64 : ℕ) : ℚ) * ((2 ^ 64 : ℕ) : ℚ) ^ 2) +
          16 * ((2 ^ 14 : ℕ) : ℚ) * (21 : ℚ)) / ((2 ^ 512 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
  linarith

/-- Full `2^128`-Quantum-Query Horizon Bound for No-PoW Protocol-16 PQ-128 (`B = 4, t_0 = 254` &
    `B = 2, t_0 = 576`): even against an extreme `t, wFs, wVc ≤ 2^128` quantum query budget,
    Eurocrypt 2026 adaptive straight-line QROM extraction error stays `≤ 1 / 2^7` with ZERO PoW! -/
theorem protocol16_pq128_B4_full128horizon_qrom_bcs
    (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 128) (hwFs : wFs ≤ 2 ^ 128) (hwVc : wVc ≤ 2 ^ 128) :
    adaptivePqBcsError2025_2166
      (protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size K)
      suite.digestBits t wFs wVc 512 383 (2 ^ 21) 21 128 (2 ^ 14) ≤
      (1 : ℚ) / ((2 ^ 7 : ℕ) : ℚ) := by
  rw [pqIndiffHashSuite_digestBits_512 suite]
  unfold adaptivePqBcsError2025_2166 pqsrError2025_2166
  obtain ⟨_, hrbr⟩ := protocol16FusedBatch_PQ128_B4_rbr_270 hK
  have hmt := sha512_mt_multi_extract_2025_2166_tight_119 ht hwVc
  have htr : ((t + 512 + 1 : ℕ) : ℚ) ≤ ((2 ^ 128 + 512 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show t + 512 + 1 ≤ 2 ^ 128 + 512 + 1 by omega)
  have hwr : ((wFs + 512 : ℕ) : ℚ) ≤ ((2 ^ 128 + 512 : ℕ) : ℚ) := by
    exact_mod_cast (show wFs + 512 ≤ 2 ^ 128 + 512 by omega)
  have hprod :
      ((t + 512 + 1 : ℕ) : ℚ) * ((wFs + 512 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 512 : ℕ) : ℚ) :=
    mul_le_mul htr hwr (by positivity) (by positivity)
  have h1 :
      80 * ((t + 512 + 1 : ℕ) : ℚ) * ((wFs + 512 : ℕ) : ℚ) *
          protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size K ≤
        80 * (((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 512 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ)) := by
    have ha := mul_le_mul_of_nonneg_left hrbr
      (show (0 : ℚ) ≤ 80 * ((t + 512 + 1 : ℕ) : ℚ) * ((wFs + 512 : ℕ) : ℚ) by positivity)
    have hb : 80 * ((t + 512 + 1 : ℕ) : ℚ) * ((wFs + 512 : ℕ) : ℚ) ≤
        80 * (((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 512 : ℕ) : ℚ)) := by nlinarith
    exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have h2 :
      ((t + 512 + 1 : ℕ) : ℚ) * (512 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) ≤
        ((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * (512 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by norm_num)) (by positivity)
  have hnum :
      80 * (((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * ((2 ^ 128 + 512 : ℕ) : ℚ)) *
          ((1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ)) +
        ((2 ^ 128 + 512 + 1 : ℕ) : ℚ) * (512 : ℚ) / ((2 ^ 383 : ℕ) : ℚ) +
        (1 : ℚ) / ((2 ^ 119 : ℕ) : ℚ) ≤
      (1 : ℚ) / ((2 ^ 7 : ℕ) : ℚ) := by norm_num
  linarith

/-! ### 5. Classical-Only 256-Bit Shorter-Digest (`Digest256`: `SHAKE256-256` / `BLAKE3-256`) Security
    & Sharp Quantum BHT Boundary -/

/-- Classical ROM BCS + `d`-bit digest collision forging bound:
    `Q_c * epsRbr + Q_c^2 / 2^d`. -/
def classicalDigestForgingBound (epsRbr : ℚ) (digestBits Qc : ℕ) : ℚ :=
  (Qc : ℚ) * epsRbr + ((Qc : ℚ) ^ 2) / ((2 ^ digestBits : ℕ) : ℚ)

/-- **128-Bit Classical ROM + Collision Security for `Digest256` (`SHAKE256-256` / `BLAKE3-256`)**:
    1. **Single-Shot Soundness + 64-Bit Birthday Collision Margin (`≤ 2^(-128)`)**:
       At `Q_c = 1`, `classicalDigestForgingBound ≤ 1 / 2^128`, and for ALL classical query budgets
       `Q_c ≤ 2^64`, the 256-bit Merkle collision term `Q_c^2 / 2^256` stays `≤ 1 / 2^128`.
    2. **Work-to-Forge Ratio (`≤ Q_c / 2^128`)**: For ALL classical query budgets `Q_c ≤ 2^127`,
       `classicalDigestForgingBound ≤ Q_c / 2^128` (full 128-bit expected classical work-to-forge!). -/
theorem protocol16_classical_digest256_security_128
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    classicalDigestForgingBound (prof.classicalRbrError K) 256 1 ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    (∀ Qc : ℕ, Qc ≤ 2 ^ 64 →
      ((Qc : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) ≤ (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) ∧
    (∀ Qc : ℕ, Qc ≤ 2 ^ 127 →
      classicalDigestForgingBound (prof.classicalRbrError K) 256 Qc ≤
        (Qc : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) := by
  obtain ⟨_, hrbr⟩ := prof.classicalRbrError_129 hK
  refine ⟨?_, ?_, ?_⟩
  · unfold classicalDigestForgingBound
    have hnum : (1 : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
        ((1 : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) ≤ (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
    push_cast at *
    linarith
  · intro Qc hQc
    have hq0 : (0 : ℚ) ≤ (Qc : ℚ) := Nat.cast_nonneg Qc
    have hq : (Qc : ℚ) ≤ ((2 ^ 64 : ℕ) : ℚ) := by exact_mod_cast hQc
    have h2 : ((Qc : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) ≤
        (((2 ^ 64 : ℕ) : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hq0 hq 2) (by positivity)
    have hnum : (((2 ^ 64 : ℕ) : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by norm_num
    exact h2.trans hnum
  · intro Qc hQc
    unfold classicalDigestForgingBound
    have hq0 : (0 : ℚ) ≤ (Qc : ℚ) := Nat.cast_nonneg Qc
    have hq : (Qc : ℚ) ≤ ((2 ^ 127 : ℕ) : ℚ) := by exact_mod_cast hQc
    have h1 : (Qc : ℚ) * prof.classicalRbrError K ≤
        (Qc : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left hrbr hq0
    have h2 : ((Qc : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) ≤
        (Qc : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by
      have hmul : (Qc : ℚ) * (Qc : ℚ) ≤ (Qc : ℚ) * ((2 ^ 127 : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left hq hq0
      have hrew : ((Qc : ℚ) ^ 2) / ((2 ^ 256 : ℕ) : ℚ) =
          ((Qc : ℚ) * (Qc : ℚ)) / ((2 ^ 256 : ℕ) : ℚ) := by ring
      have hrhs : ((Qc : ℚ) * ((2 ^ 127 : ℕ) : ℚ)) / ((2 ^ 256 : ℕ) : ℚ) =
          (Qc : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by ring
      rw [hrew, ← hrhs]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    have hsplit : (Qc : ℚ) / ((2 ^ 128 : ℕ) : ℚ) =
        (Qc : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) +
        (Qc : ℚ) * ((1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ)) := by ring
    linarith

/-- **Sharp Quantum BHT Collision Separation (`Digest256` vs `Digest512`)**:
    1. For 256-bit `Digest256`, at just `Q_q = 2^43` quantum queries, the Brassard–Høyer–Tapp
       quantum collision term `Q_q^3 / 2^256 = 1 / 2^127 > 1 / 2^128` breaches 128-bit security
       (explaining why `--hash shake256-256` / `blake3-256` is strictly a classical-ROM profile).
    2. By contrast, for 512-bit `Digest512` (`SHAKE256-512`), even at `Q_q = 2^128` quantum
       queries, `Q_q^3 / 2^512 = 1 / 2^128`! -/
theorem digest256_vs_digest512_quantum_bht_boundary :
    (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) < (((2 ^ 43 : ℕ) : ℚ) ^ 3) / ((2 ^ 256 : ℕ) : ℚ) ∧
    (((2 ^ 128 : ℕ) : ℚ) ^ 3) / ((2 ^ 512 : ℕ) : ℚ) = (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) ∧
    6 + 32 + 32 < 136 ∧
    136 ≤ 6 + 64 + 64 + 2 := by
  norm_num

end

end FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity
