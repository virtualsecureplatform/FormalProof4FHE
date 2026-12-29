module
public import FormalProof4FHE.HasteBoots.Protocol15BatchSecurity

@[expose] public section

/-! Classical security experiments and conditional QROM bounds for **HasteBoots Protocol 16 (`--v16`)**:
1. **Virtual-CMux & Virtual-Input Witness Table Elimination**:
   Eliminates the 5 algebraically redundant Role-0 witness tables (`ac[1..4], in[0..2]`, cutting
   committed Role-0 witness tables from `25 -> 20` per gate and `lift_vars = 3` physical rows from
   `90 -> 66` per gate), drops Role-2's redundant `input` table (`27 -> 26` tables/gate), and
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
   - Bounds the modeled `GoldilocksExtension6` RBR error by `≤ 2^(-270)` for `B ∈ {2, 4}` (`t_0 ∈ {576, 254}`)
     and `≤ 2^(-266)` for `B = 8` (`t_0 = 168`) across all `1 ≤ K ≤ 1024` with `pow_bits = 0`.
   - Checks the CMS expression and the Theorem 11.3 extraction bound numerically.
     Applying either bound requires a separate protocol reduction and resource accounting.
   - Proves **128-bit classical ROM + collision security** for 256-bit `Digest256` (`SHAKE256-256` /
     `BLAKE3-256`) up to `Q_c ≤ 2^63` (`≤ 2^(-128)`) and work security up to `Q_c ≤ 2^127`, alongside
     a comparison of the cubic term at `Q_q = 2^43` (`Q_q^3 / 2^256 = 2^(-127) > 2^(-128)`) for
     the shorter digest. This comparison concerns the error expression only. -/

namespace FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeFields (goldilocksModulus)
open WhirParameters WhirSoundness WhirPbsSoundness WhirRomSecurity LiftWhirAndGkr
open WhirClassicalRounds (Dimensions)
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput GoldPbsCorrect GoldPbsExtracts)
open Protocol15BatchSecurity (epsBatchFoldSparse epsBatchFoldSparse_nonneg epsBatchFoldSparse_mono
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

/-- At `lift_vars = 3` the reference layout has five full tables
    and twenty duplicated ones. The fused verifier has two full tables
    (the increment and incoming accumulator) and eighteen duplicated
    tables (sixteen digits and two borrows). The proof budget retains
    its conservative row cap. -/
theorem protocol16_witness_row_reduction :
    2 * 6 + 18 * 3 = 66 ∧
    5 * 6 + 20 * 3 = 90 ∧
    90 - 66 = 24 ∧
    66 ≤ 138 ∧
    25 - 20 = 5 ∧
    27 - 26 = 1 := by
  decide

/-- Main-opening order for the lifted verifier with eight logical rows.
    The first three stages are shared by the batch. Each gate then
    contributes three full tables and two groups of eight duplicated
    tables. Repeated addresses have separate powers of ρ. -/
theorem virtualBatchFold_support (K : ℕ) :
    let half := (728 * 4 + 1023) / 1024
    let full := 2 * half
    (18 * half + 2 * full) * K + 16 * full = 66 * K + 96 ∧
    (16 * half + full) * K + 16 * full + 18 * half * K +
      (3 * full + 2 * 8 * half) * K = 174 * K + 96 ∧
    174 * K + 96 ≤ 320 * K + 96 ∧ 66 * K + 96 ≤ 138 * K + 192 := by
  dsimp
  omega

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

open scoped Classical in
/-- Local knowledge transition for the two shared-key folds. The committed residual
    polynomial at each coordinate is fixed before sampling. The witness is carried
    unchanged. A bad transition needs some new witness, even if chosen after the draw.
    For K = 1 every polynomial is constant, so checking at one point suffices. -/
theorem sharedKeyFold_bad_transition {F I W : Type} [Field F] [Fintype F]
    {K draws : ℕ} (hK : 0 < K) (residual : I → Polynomial F)
    (degree : ∀ i, (residual i).natDegree ≤ K - 1)
    (valid : W → Prop) :
    let before := fun w => valid w ∧ ∀ i, residual i = 0
    let after := fun (τ : Fin draws → F) w =>
      valid w ∧ ∀ i j, (∑ g ∈ Finset.range K, (residual i).coeff g * τ j ^ g) = 0
    ((Finset.univ.filter (fun τ => ∃ w, ¬ before w ∧ after τ w)).card : ℚ) /
        Fintype.card (Fin draws → F) ≤ epsSharedKeyFold draws K (Fintype.card F) := by
  classical
  dsimp only
  by_cases hz : ∀ i, residual i = 0
  · simp [hz, epsSharedKeyFold_nonneg]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  let roots := (residual i).roots.toFinset
  have hc : roots.card ≤ K - 1 :=
    (Multiset.toFinset_card_le _).trans (sharedKeyFold_poly_roots_le _ hi (degree i))
  have hsub : (Finset.univ.filter (fun τ : Fin draws → F =>
      ∃ w, ¬ (valid w ∧ ∀ a, residual a = 0) ∧
        valid w ∧ ∀ a j, (∑ g ∈ Finset.range K, (residual a).coeff g * τ j ^ g) = 0)) ⊆
      Fintype.piFinset (fun _ : Fin draws => roots) := by
    intro τ hτ
    obtain ⟨_, _, _, h⟩ := (Finset.mem_filter.mp hτ).2
    apply Fintype.mem_piFinset.mpr
    intro j
    have hd : (residual i).natDegree < K := Nat.lt_of_le_of_lt (degree i) (by omega)
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hi, Polynomial.IsRoot.def, Polynomial.eval_eq_sum_range' hd]
    exact h i j
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  unfold epsSharedKeyFold
  gcongr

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

open scoped Classical in
/-- Local BatchFold transition. The residuals are fixed before the challenge.
    This counts the challenges hiding any discrepancy in the ordered vector,
    including vectors with repeated entries. -/
theorem batchFold_power_transition {E : Type} [Field E] [Fintype E]
    {M : ℕ} (diff : Fin M → E) (bad : ∃ i, diff i ≠ 0) :
    ((Finset.univ.filter (fun x : E => (∑ i, diff i * x ^ i.val) = 0)).card : ℚ) /
      Fintype.card E ≤ (M : ℚ) / Fintype.card E := by
  classical
  let p := ∑ i, Polynomial.C (diff i) * Polynomial.X ^ i.val
  obtain ⟨i, hi⟩ := bad
  have hn : p ≠ 0 := by
    intro h
    have hc := congrArg (fun f : Polynomial E => f.coeff i.val) h
    simp [p, Polynomial.coeff_X_pow, ← Fin.ext_iff] at hc
    exact hi hc
  have hd : p.natDegree ≤ M := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le j.val).trans j.isLt.le)
  have hs : (Finset.univ.filter (fun x : E => (∑ j, diff j * x ^ j.val) = 0)) ⊆
      p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def]
    simpa [p, Polynomial.eval_finsetSum] using (Finset.mem_filter.mp hx).2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd)))) (by positivity)

open scoped Classical in
/-- One challenge compresses lanes and queries within each row. A single
    inconsistent row suffices to bound the event that all errors disappear.
    The second challenge compresses the surviving rows with independent powers. -/
theorem batchFold_two_challenges {E : Type} [Field E] [Fintype E]
    {M q width : ℕ} (diff : Fin M → Fin (q * width) → E)
    (bad : ∃ i j, diff i j ≠ 0) :
    let row := fun (γ : E) i => ∑ j, diff i j * γ ^ j.val
    ((Finset.univ.filter (fun γ => ∀ i, row γ i = 0)).card : ℚ) / Fintype.card E ≤
        epsBatch q width (Fintype.card E) ∧
    ∀ γ, (∃ i, row γ i ≠ 0) →
      ((Finset.univ.filter (fun ρ : E => (∑ i, row γ i * ρ ^ i.val) = 0)).card : ℚ) /
        Fintype.card E ≤ (M : ℚ) / Fintype.card E := by
  classical
  obtain ⟨i, j, h⟩ := bad
  refine ⟨?_, fun γ hγ => batchFold_power_transition _ hγ⟩
  refine le_trans ?_ (batchFold_power_transition (diff i) ⟨j, h⟩)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro γ hγ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2 i⟩

open scoped Classical in
/-- The Rust prover transmits the constant and quadratic coefficients.
    Its reconstructed polynomial has the claimed Boolean sum, so a wrong
    running sum can become correct on at most two fresh field challenges. -/
theorem batchFold_projective_transition {E : Type} [Field E] [Fintype E]
    (σ h₀ c₂ : E) (truth : Polynomial E) (hd : truth.natDegree ≤ 2)
    (wrong : σ ≠ truth.eval 0 + truth.eval 1) :
    ((Finset.univ.filter (fun x : E =>
      h₀ + (σ - h₀ - h₀ - c₂) * x + c₂ * x ^ 2 = truth.eval x)).card : ℚ) /
        Fintype.card E ≤ 2 / (Fintype.card E : ℚ) := by
  classical
  let p := Polynomial.C h₀ + Polynomial.C (σ - h₀ - h₀ - c₂) * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2
  have hp : p.eval 0 + p.eval 1 = σ := by simp [p]; ring
  have hn : p - truth ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hp
    exact wrong hp.symm
  have deg : p.natDegree ≤ 2 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  have hc := (Polynomial.card_roots' (p - truth)).trans
    ((Polynomial.natDegree_sub_le p truth).trans (max_le deg hd))
  have hs : (Finset.univ.filter (fun x : E =>
      h₀ + (σ - h₀ - h₀ - c₂) * x + c₂ * x ^ 2 = truth.eval x)) ⊆
      (p - truth).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    simpa [p] using (Finset.mem_filter.mp hx).2
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans hc)

section
open scoped Classical
set_option maxHeartbeats 1000000

/-- Average over a fresh uniform challenge. Outside the exceptional set the
    remaining error is bounded uniformly, even for adaptive continuations. -/
theorem batchFold_average {E : Type} [Fintype E] [Nonempty E]
    (bad : E → Prop) (cost : E → ℚ) (bound : ℚ) (hb : 0 ≤ bound)
    (hit : ∀ x, bad x → cost x ≤ 1) (miss : ∀ x, ¬bad x → cost x ≤ bound) :
    (∑ x, cost x) / Fintype.card E ≤
      ((Finset.univ.filter bad).card : ℚ) / Fintype.card E + bound := by
  classical
  have hc : (0 : ℚ) < Fintype.card E := by positivity
  have hsum : (∑ x, cost x) ≤ ∑ x, ((if bad x then (1 : ℚ) else 0) + bound) := by
    apply Finset.sum_le_sum
    intro x _
    split
    · exact (hit x ‹bad x›).trans (le_add_of_nonneg_right hb)
    · simpa using miss x ‹¬bad x›
  refine (div_le_div_of_nonneg_right hsum hc.le).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, add_div, mul_div_cancel_left₀ _ hc.ne']

/-- Difference between the sent and honest projective quadratics. The two
    coefficient differences may depend on every previous challenge. -/
def batchFoldNext {E : Type} [Field E] (δ : E) (c : E × E) (x : E) : E :=
  c.1 + (δ - c.1 - c.1 - c.2) * x + c.2 * x ^ 2

theorem batchFoldNext_sub {E : Type} [Field E] (s t : E) (a b : E × E) (x : E) :
    batchFoldNext (s - t) (a - b) x = batchFoldNext s a x - batchFoldNext t b x := by
  change batchFoldNext (s - t) (a.1 - b.1, a.2 - b.2) x = _
  simp only [batchFoldNext]
  ring

/-- Probability of a running discrepancy ever vanishing. The history stores
    the newest challenge first. The terminal opening must bind the true sum. -/
def batchFoldMerge {E : Type} [Field E] [Fintype E] (send : List E → E × E) :
    ℕ → List E → E → ℚ
  | 0, _, δ => if δ = 0 then 1 else 0
  | n + 1, history, δ => if δ = 0 then 1 else
      (∑ x : E, batchFoldMerge send n (x :: history)
        (batchFoldNext δ (send history) x)) / Fintype.card E

theorem batchFoldMerge_le {E : Type} [Field E] [Fintype E] (send : List E → E × E)
    (n : ℕ) (history : List E) (δ : E) (hne : δ ≠ 0) :
    batchFoldMerge send n history δ ≤ (2 * (n : ℚ)) / Fintype.card E := by
  classical
  induction n generalizing history δ with
  | zero => simp [batchFoldMerge, hne]
  | succ n ih =>
    rw [batchFoldMerge, ite_eq_right hne]
    let bad := fun x => batchFoldNext δ (send history) x = 0
    have hbad : ((Finset.univ.filter bad).card : ℚ) / Fintype.card E ≤
        2 / (Fintype.card E : ℚ) := by
      simpa [bad, batchFoldNext] using! batchFold_projective_transition δ (send history).1
        (send history).2 0 (by simp) (by simpa using hne)
    refine (batchFold_average bad _ (2 * (n : ℚ) / Fintype.card E) (by positivity)
      ?_ (fun x hx => ih _ _ hx)).trans ?_
    · intro x hx
      change batchFoldNext δ (send history) x = 0 at hx
      rw [hx]
      cases n <;> simp [batchFoldMerge]
    · refine (add_le_add_left hbad _).trans ?_
      push_cast
      exact le_of_eq (by ring)

/-- Adaptive BatchFold over a uniform field. Short rows are zero-padded.
    This bounds loss before the terminal opening, which is charged separately. -/
theorem batchFold_adaptive_error {E : Type} [Field E] [Fintype E]
    {M q width : ℕ} (diff : Fin M → Fin (q * width) → E)
    (bad : ∃ i j, diff i j ≠ 0) (send : List E → E × E) (d : ℕ) :
    let row := fun (γ : E) i => ∑ j, diff i j * γ ^ j.val
    let start := fun (γ ρ : E) => ∑ i, row γ i * ρ ^ i.val
    let run := fun γ => if ∀ i, row γ i = 0 then (1 : ℚ) else
      (∑ ρ, batchFoldMerge send d [ρ, γ] (start γ ρ)) / Fintype.card E
    (∑ γ, run γ) / Fintype.card E ≤
      epsBatch q width (Fintype.card E) + epsBatchFoldSparse M d (Fintype.card E) := by
  classical
  intro row start run
  obtain ⟨hγ, hρ⟩ := batchFold_two_challenges diff bad
  refine (batchFold_average (fun γ => ∀ i, row γ i = 0) run (epsBatchFoldSparse M d (Fintype.card E))
    (epsBatchFoldSparse_nonneg M d _) ?_ ?_).trans ?_
  rotate_left 2
  · apply add_le_add_left
    simpa [row] using! hγ
  · intro γ h
    simp [run, h]
  intro γ h
  dsimp only [run]
  rw [ite_eq_right h]
  push Not at h
  refine (batchFold_average (fun ρ => start γ ρ = 0) _
    (2 * (d : ℚ) / Fintype.card E) (by positivity) ?_
    (fun ρ hne => batchFoldMerge_le send d [ρ, γ] _ hne)).trans ?_
  · intro ρ he
    rw [he]
    cases d <;> simp [batchFoldMerge]
  · refine (add_le_add_left (hρ γ h) _).trans ?_
    unfold epsBatchFoldSparse
    push_cast
    exact le_of_eq (by ring)


/-- The prover and the honest calculation each update their own running sum.
    Unlike the first-merge bound, this continues after a collision. The final
    payoff is the conditional probability that the terminal checks accept. -/
def batchFoldPlay {E : Type} [Field E] [Fintype E]
    (sent honest : List E → E × E) (finish : List E → E → E → ℚ) :
    ℕ → List E → E → E → ℚ
  | 0, h, a, b => finish h a b
  | n + 1, h, a, b =>
    (∑ x : E, batchFoldPlay sent honest finish n (x :: h)
      (batchFoldNext a (sent h) x) (batchFoldNext b (honest h) x)) / Fintype.card E

private theorem batchFold_avg_le {E : Type} [Fintype E] [Nonempty E]
    {f g : E → ℚ} {c : ℚ} (h : ∀ x, f x ≤ g x + c) :
    (∑ x, f x) / Fintype.card E ≤ (∑ x, g x) / Fintype.card E + c := by
  have hc : (0 : ℚ) < Fintype.card E := by positivity
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) hc.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hc.ne']

private theorem batchFoldPlay_le_one {E : Type} [Field E] [Fintype E]
    (sent honest : List E → E × E) (finish : List E → E → E → ℚ)
    (h1 : ∀ h a b, finish h a b ≤ 1) (n : ℕ) (h : List E) (a b : E) :
    batchFoldPlay sent honest finish n h a b ≤ 1 := by
  induction n generalizing h a b with
  | zero => exact h1 h a b
  | succ n ih =>
    rw [batchFoldPlay]
    have hc : (0 : ℚ) < Fintype.card E := by positivity
    apply (div_le_iff₀ hc).mpr
    refine (Finset.sum_le_sum (fun x _ => ih (x :: h)
      (batchFoldNext a (sent h) x) (batchFoldNext b (honest h) x))).trans ?_
    simp

private theorem batchFoldPlay_le_merge {E : Type} [Field E] [Fintype E]
    (sent honest : List E → E × E) (finish : List E → E → E → ℚ)
    (h1 : ∀ h a b, finish h a b ≤ 1) {η : ℚ} (hη : 0 ≤ η)
    (hb : ∀ h a b, a ≠ b → finish h a b ≤ η)
    (n : ℕ) (h : List E) (a b : E) :
    batchFoldPlay sent honest finish n h a b ≤
      batchFoldMerge (sent - honest) n h (a - b) + η := by
  classical
  induction n generalizing h a b with
  | zero =>
    rw [batchFoldPlay, batchFoldMerge]
    split
    · exact (h1 h a b).trans (le_add_of_nonneg_right hη)
    · rw [zero_add]
      exact hb h a b (sub_ne_zero.mp ‹_›)
  | succ n ih =>
    rw [batchFoldMerge]
    split
    · exact (batchFoldPlay_le_one sent honest finish h1 _ _ _ _).trans
        (le_add_of_nonneg_right hη)
    · rw [batchFoldPlay]
      apply batchFold_avg_le
      intro x
      rw [Pi.sub_apply, batchFoldNext_sub]
      exact ih _ _ _

/-- Charge terminal binding once, even for adaptive quadratic messages and
    terminal tests depending on the entire challenge history. The initial
    discrepancy is the power compression of the fixed row discrepancies. -/
theorem batchFold_acceptance_error {E : Type} [Field E] [Fintype E]
    {M q width : ℕ} (diff : Fin M → Fin (q * width) → E)
    (bad : ∃ i j, diff i j ≠ 0) (sent honest : List E → E × E)
    (finish : List E → E → E → ℚ) (h1 : ∀ h a b, finish h a b ≤ 1)
    {η : ℚ} (hη : 0 ≤ η) (hb : ∀ h a b, a ≠ b → finish h a b ≤ η)
    (truth : E → E → E) (d : ℕ) :
    let row := fun (γ : E) i => ∑ j, diff i j * γ ^ j.val
    let start := fun (γ ρ : E) => ∑ i, row γ i * ρ ^ i.val
    let run := fun γ => (∑ ρ, batchFoldPlay sent honest finish d [ρ, γ]
      (start γ ρ + truth γ ρ) (truth γ ρ)) / Fintype.card E
    (∑ γ, run γ) / Fintype.card E ≤
      epsBatch q width (Fintype.card E) + epsBatchFoldSparse M d (Fintype.card E) + η := by
  classical
  intro row start run
  refine le_trans ?_ (add_le_add_left (batchFold_adaptive_error diff bad (sent - honest) d) η)
  apply batchFold_avg_le
  intro γ
  dsimp only [run]
  split
  · refine le_trans ?_ (le_add_of_nonneg_right hη)
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card E)).mpr
    refine (Finset.sum_le_sum (fun ρ _ => batchFoldPlay_le_one sent honest finish h1
      d [ρ, γ] (start γ ρ + truth γ ρ) (truth γ ρ))).trans ?_
    simp
  · apply batchFold_avg_le
    intro ρ
    simpa only [add_sub_cancel_right] using batchFoldPlay_le_merge sent honest finish h1 hη hb
      d [ρ, γ] (start γ ρ + truth γ ρ) (truth γ ρ)

end

/-- The 5-bit key-switch decomposition uses one lookup per digit, with
    twelve internal borrows. Count the five groups of plain opening requests:
    input, product, shared key, decomposition and extraction. -/
theorem keySwitchBatchFold_support (K : ℕ) :
    let digits := (64 + 4) / 5
    let borrow := digits - 1
    digits = 13 ∧ (digits + 1 + borrow) * K + digits = 26 * K + 13 ∧
    digits * K + (digits + 1) * K + digits + (digits + borrow) * K + K = 53 * K + 13 ∧
    53 * K + 13 ≤ 56 * K + 39 := by
  dsimp
  omega

/-- Extra exceptional challenges for the switching table path
    (1, η, ..., η^(26K+12)). The interpolation calculation in
    HayateEta bounds all three rates for K ≤ 1024. -/
abbrev keyEtaLimit : ℕ := 2 ^ 103

/-- Per lookup, allow a comparison tuple of width at most three and
    a public table of at most 1024 entries. Count collisions of one
    invalid tuple with any table entry before the grand product.
    Also charge rejection of the first reciprocal challenge, including
    zero, so the estimate requires no uniformity after rejection. -/
abbrev lookupExtra : ℕ := 2 * 1024 + (1024 + 1)

def epsHayateMultGkr (n requests fieldSize : ℕ) : ℚ :=
  epsLogUpGkrSingle n fieldSize +
    ((n * requests + requests * 2 ^ n + lookupExtra * requests : ℕ) : ℚ) / fieldSize

/-- Keep the earlier algebraic allowance and separately reserve up
    to 2^16 packed events per gate. Each has a per-lane numerator
    at most 128 and uses four or eight independent lanes. This is
    an explicit budget, conditional on a matching event ledger. -/
def hayateAlgebraicAllowance (fieldSize : ℕ) : ℚ :=
  ((2^16 + 2^16 * 128^6 : ℕ) : ℚ) / fieldSize

theorem packed_allowance {calls : ℕ} (cap : calls ≤ 2^16) :
    pbsAlgebraicPiopError goldExt4Size +
      calls * ((128 : ℚ) / goldilocksPrime)^4 ≤ hayateAlgebraicAllowance goldExt4Size ∧
    pbsAlgebraicPiopError goldExt6Size +
      calls * ((128 : ℚ) / goldilocksPrime)^8 ≤ hayateAlgebraicAllowance goldExt6Size := by
  have h : (calls : ℚ) ≤ 2^16 := by exact_mod_cast cap
  constructor
  · refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))).trans ?_
    norm_num [pbsAlgebraicPiopError,hayateAlgebraicAllowance,goldExt4Size,goldilocksPrime]
  · refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))).trans ?_
    norm_num [pbsAlgebraicPiopError,hayateAlgebraicAllowance,goldExt6Size,goldilocksPrime]

/-- Modeled RBR error for `K`-gate Fused Virtual Multi-PBS (`Protocol 16`,
    `PROTOCOL_VERSION_GKR_VIRTUAL = 16`) parameterized over shared-key fold challenge count `numTaus`
    (`3` for `E_4`, `6` for `E_6`), extension field size `fieldSize` (`goldExt4Size` for Classical-128,
    `goldExt6Size` for Post-Quantum QROM PQ-128), and column/lane width `pcsWidth` (`4` for `E_4`, `8` for `E_6`):
    - Per-gate Virtual-CMux & Virtual-Monomial algebraic PIOP (`K * hayateAlgebraicAllowance`)
    - `numTaus`-challenge Shared-Key Folded Hadamard (Role-0) + Product (Role-2) (`2 * epsSharedKeyFold`)
    - ONE cross-gate fused Role-0 `(21 + 10 = 31)`-var `18`-table Multiplicative-GKR (`K ≤ 1024`)
    - ONE cross-gate fused Role-2 `(13 + 10 = 23)`-var `13`-table Multiplicative-GKR (`K ≤ 1024`)
    - Compacted Role-0 `BatchFold` + Unit-Column LiftWHIR (at most `138 * K + 192` rows, `pow_bits = 0`)
    - Compacted Role-2 `PlainBatchFold` + Unit-Column WHIR (`26 * K + 13` tables, `pow_bits = 0`). -/
-- Each stage query list has a usize length. Charge the full 64-bit range for γ.
def protocol16FusedBatchRbrError (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize K : ℕ) : ℚ :=
  (K : ℚ) * hayateAlgebraicAllowance fieldSize +
    2 * epsSharedKeyFold numTaus K goldilocksPrime +
    epsHayateMultGkr 31 18 fieldSize +
    epsHayateMultGkr 23 13 fieldSize +
    (epsBatchFoldSparse (320 * K + 96) 18 fieldSize +
      step6PowLiftWhirRbrError round7AgreementUpper mainSched 0 (138 * K + 192) 0 (2 ^ 64) pcsWidth fieldSize +
      epsTwoRoundDeepOodZk2026_3053 mainSched.numVars mainSched.logBlowup 0 fieldSize) +
    (epsBatchFoldSparse (56 * K + 39) 11 fieldSize +
      (keyEtaLimit : ℚ) / fieldSize +
      step6PowMultiRootWhirRbrError round7AgreementUpper keySched 0 (26 * K + 13) (2 ^ 64) pcsWidth fieldSize)

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem protocol16FusedBatch_mono_K (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    protocol16FusedBatchRbrError mainSched keySched numTaus pcsWidth fieldSize K₁ ≤
      protocol16FusedBatchRbrError mainSched keySched numTaus pcsWidth fieldSize K₂ := by
  unfold protocol16FusedBatchRbrError step6PowLiftWhirRbrError step6PowMultiRootWhirRbrError
  have hpiop0 : 0 ≤ hayateAlgebraicAllowance fieldSize := by
    unfold hayateAlgebraicAllowance; positivity
  have h1 : (K₁ : ℚ) * hayateAlgebraicAllowance fieldSize ≤
      (K₂ : ℚ) * hayateAlgebraicAllowance fieldSize :=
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
      mainUnitColB4Schedule, keyUnitColB4Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB4Schedule, keyUnitColB4Schedule, hayateAlgebraicAllowance,
      epsHayateMultGkr, lookupExtra, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit,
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
      mainUnitColB8Schedule, keyUnitColB8Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB8Schedule, keyUnitColB8Schedule, hayateAlgebraicAllowance,
      epsHayateMultGkr, lookupExtra, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit,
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
      mainUnitColB2Schedule, keyUnitColB2Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size 1024 +
        WhirCandidateLedger.extra ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    simp only [WhirCandidateLedger.extra, protocol16FusedBatchRbrError, epsSharedKeyFold,
      epsBatchFoldSparse, mainUnitColB2Schedule, keyUnitColB2Schedule, hayateAlgebraicAllowance,
      epsHayateMultGkr, lookupExtra, epsLogUpGkrSingle, step6PowLiftWhirRbrError,
      step6PowMultiRootWhirRbrError, step5PowWhirRbrError, round7AgreementUpper,
      errBeyondJohnson, bjAgreementUpper, oneMinusDeltaUpper, epsBjLiftDeepZk,
      epsTwoRoundDeepOodZk2026_3053, epsBatch, epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit,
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

/-- One tape-fixed batch submission for `K`-gate Fused Virtual Multi-PBS (`Protocol 16`,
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
      mainPq128B4Schedule, keyPq128B4Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B4Schedule, keyPq128B4Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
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
      mainPq128B2Schedule, keyPq128B2Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B2Schedule, keyPq128B2Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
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
      mainPq128B8Schedule, keyPq128B8Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
      WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    norm_num
  have hmax :
      protocol16FusedBatchRbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size 1024 ≤
        (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by
    simp only [protocol16FusedBatchRbrError, epsSharedKeyFold, epsBatchFoldSparse,
      mainPq128B8Schedule, keyPq128B8Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
      epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
      step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
      oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
      epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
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

/-- Arithmetic check of the supplied CMS expression for the three profiles. -/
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

/-- Pointwise upper bound inside the extraction estimate of Chiesa et al. (2025/2166,
    Thm. 11.3), after substituting Thms. 6.10 and 8.3. The Merkle bounds eliminate
    the multi-extractor mass. Bounding each remaining mass separately covers every
    feasible split. Here qDec sums the two relaxed committed-relation decider costs,
    qs bounds q_y + q_Π + ℓ_max * n'_y, and nY counts implicit input strings.
    The default profile uses r_min = 383 and ℓ_max ≤ 2^21. -/
def bcsExtractionError (eps : ℚ) (sigma k t wFs wVc qV qDec qs nY : ℕ) (rMin : ℕ := 383) : ℚ :=
  let denominator := ((2 ^ sigma : ℕ) : ℚ)
  let extract := 8 * (nY : ℚ) * (2 ^ 21) / denominator
  let offline := (160 * (wVc : ℚ) * ((2 * t + 1 : ℕ) : ℚ) ^ 2 +
    16 * (qs : ℚ) * 21) / denominator
  let online := 240 * ((wVc + qDec : ℕ) : ℚ) *
    ((t + 1 + qV + k + qDec : ℕ) : ℚ) ^ 2 / denominator
  let comm := 240 * ((t + 1 + k + qV + 1 : ℕ) : ℚ) / denominator
  4 * pqsrError2025_2166 eps t wFs k rMin + 4 * extract + 8 * offline +
    4 * online + 2 * (qV : ℚ) ^ 2 * comm

/-- Conservative resource envelope for both layouts. Each of qV, qDec, qs and nY
    may be as large as 2^64. Establishing the profile limits is a separate obligation. -/
def pq128BcsError (eps : ℚ) (sigma k t wFs wVc : ℕ) (rMin : ℕ := 383) : ℚ :=
  bcsExtractionError eps sigma k t wFs wVc (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) rMin

theorem bcsExtractionError_le_profile {eps : ℚ} {sigma k t wFs wVc qV qDec qs nY : ℕ}
    (hV : qV ≤ 2 ^ 64) (hDec : qDec ≤ 2 ^ 64) (hQs : qs ≤ 2 ^ 64) (hY : nY ≤ 2 ^ 64) :
    bcsExtractionError eps sigma k t wFs wVc qV qDec qs nY ≤
      pq128BcsError eps sigma k t wFs wVc := by
  unfold pq128BcsError bcsExtractionError
  dsimp only
  gcongr

theorem pq128BcsError_mono {eps cap : ℚ} {sigma k t wFs wVc limit : ℕ}
    (h0 : 0 ≤ eps) (he : eps ≤ cap)
    (ht : t ≤ limit) (hf : wFs ≤ limit) (hv : wVc ≤ limit) :
    pq128BcsError eps sigma k t wFs wVc ≤ pq128BcsError cap sigma k limit limit limit := by
  unfold pq128BcsError bcsExtractionError pqsrError2025_2166
  dsimp only
  gcongr

/-- The per-round randomness term needs only a 227-bit lower bound in this
    resource range. The proof is uniform over the actual number of rounds
    and all query allocations below the indicated ceilings. -/
theorem bcsExtractionError_uniform {eps : ℚ} (suite : PqIndiffHashSuite2026_128)
    {k t wFs wVc qV qDec qs nY rMin : ℕ}
    (hr : 227 ≤ rMin) (hk : k ≤ 2 ^ 32)
    (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ))
    (ht : t ≤ 2 ^ 64) (hf : wFs ≤ 2 ^ 64) (hv : wVc ≤ 2 ^ 64)
    (hV : qV ≤ 2 ^ 64) (hDec : qDec ≤ 2 ^ 64) (hQs : qs ≤ 2 ^ 64) (hY : nY ≤ 2 ^ 64) :
    bcsExtractionError eps suite.digestBits k t wFs wVc qV qDec qs nY rMin ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  rw [pqIndiffHashSuite_digestBits_512 suite]
  calc
    _ ≤ bcsExtractionError ((1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ)) 512 (2 ^ 32)
        (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) (2 ^ 64) 227 := by
      unfold bcsExtractionError pqsrError2025_2166
      dsimp only
      gcongr
    _ ≤ _ := by norm_num [bcsExtractionError, pqsrError2025_2166]

theorem pq128BcsError_rounds {eps : ℚ} (suite : PqIndiffHashSuite2026_128)
    {k t wFs wVc : ℕ} (hk : k ≤ 2 ^ 32) (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ))
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64) :
    pq128BcsError eps suite.digestBits k t wFs wVc ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  exact bcsExtractionError_uniform suite (by decide : 227 ≤ 383) hk h0 he ht hwFs hwVc
    le_rfl le_rfl le_rfl le_rfl

theorem pq128BcsError_128 {eps : ℚ} (suite : PqIndiffHashSuite2026_128)
    {t wFs wVc : ℕ} (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ))
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64) :
    pq128BcsError eps suite.digestBits 256 t wFs wVc ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  exact pq128BcsError_rounds suite (by decide) h0 he ht hwFs hwVc

/-- Real query masses may be fractional. Round each mass up separately,
    without requiring the sum of the rounded bounds to fit in t. The clock
    counts all interactive rounds, including every sumcheck message. -/
theorem pq128Bcs_feasible_split {eps : ℚ} (suite : PqIndiffHashSuite2026_128)
    {t k qV qDec qs nY : ℕ} {wFs wVc wExtract : ℝ}
    (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ))
    (ht : t ≤ 2 ^ 64) (hk : k ≤ 2 ^ 32)
    (hf : 0 ≤ wFs) (hv : 0 ≤ wVc) (hx : 0 ≤ wExtract)
    (hsplit : wFs + wVc + wExtract ≤ (t : ℝ))
    (hV : qV ≤ 2 ^ 64) (hDec : qDec ≤ 2 ^ 64) (hQs : qs ≤ 2 ^ 64) (hY : nY ≤ 2 ^ 64) :
    bcsExtractionError eps suite.digestBits k t ⌈wFs⌉₊ ⌈wVc⌉₊ qV qDec qs nY ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  have hf' : ⌈wFs⌉₊ ≤ t := Nat.ceil_le.mpr (by linarith)
  have hv' : ⌈wVc⌉₊ ≤ t := Nat.ceil_le.mpr (by linarith)
  exact (bcsExtractionError_le_profile hV hDec hQs hY).trans
    (pq128BcsError_rounds suite hk h0 he ht (hf'.trans ht) (hv'.trans ht))

/-- In the explicit-tree model the verifier hashes at most one leaf and 21
    ancestors per query, plus one Fiat-Shamir call per round. Each decider can
    rebuild all its trees, charging at most twice their leaf count. Here nIn and
    nOut count implicit strings. The output selection contains no repetitions.
    The counts are upper bounds, so repeated queries can be charged separately. -/
theorem pq128Bcs_tree_budget {eps : ℚ} (suite : PqIndiffHashSuite2026_128)
    {k t wFs wVc qV qDec qInput qProof nIn nOut : ℕ}
    (h0 : 0 ≤ eps) (he : eps ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ))
    (hk : k ≤ 2 ^ 32) (ht : t ≤ 2 ^ 64) (hf : wFs ≤ t) (hv : wVc ≤ t)
    (hn : nIn ≤ 2 ^ 21) (hout : nOut ≤ nIn + k)
    (hi : qInput ≤ nIn * 2 ^ 21) (hp : qProof ≤ k * 2 ^ 21)
    (hver : qV ≤ k + 22 * (qInput + qProof))
    (hdec : qDec ≤ (nIn + nOut) * 2 ^ 22) :
    bcsExtractionError eps suite.digestBits k t wFs wVc qV qDec
      (qInput + qProof + 2 ^ 21 * nOut) nIn ≤ (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  refine le_trans ?_ (pq128BcsError_rounds suite hk h0 he ht (hf.trans ht) (hv.trans ht))
  apply bcsExtractionError_le_profile <;> omega

/-- One uniform E6 element has more than 383 bits of min-entropy. This
    cardinality check does not identify the compiler's per-round coin space. -/
theorem pq128_extension_cardinality :
    2 ^ 383 < goldExt6Size ∧ goldExt6Size < 2 ^ 384 := by
  decide

/-- All encoded domains shrink from their initial size. A WHIR column is one
    alphabet symbol in this model, irrespective of the packing width. -/
theorem pq128_whir_domain_bound (prof : Protocol16BlowupProfile) (i : ℕ) :
    prof.pq128Schedules.1.roundDomainBits i ≤ 21 ∧
    prof.pq128Schedules.2.roundDomainBits i ≤ 21 := by
  have init : prof.pq128Schedules.1.numVars + prof.pq128Schedules.1.logBlowup ≤ 21 ∧
      prof.pq128Schedules.2.numVars + prof.pq128Schedules.2.logBlowup ≤ 21 := by
    cases prof <;> decide
  exact ⟨(Nat.sub_le _ _).trans init.1, (Nat.sub_le _ _).trans init.2⟩

/-- Numerical extraction bound conditional on the RBR model and resource envelope. -/
theorem protocol16_pq128_adaptive_qrom_bcs_128
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64) :
    pq128BcsError (prof.pq128RbrError K) suite.digestBits 256 t wFs wVc ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  obtain ⟨h0, he⟩ := prof.pq128RbrError_266 hK
  exact pq128BcsError_128 suite h0 he ht hwFs hwVc

/-- Extracted circuit witnesses for a fused batch, before any DAG output check. -/
structure BatchExtraction (K r m k : ℕ) where
  circuits : Fin K → WhirGateLayout.Circuit r m k
  arithmetic : Fin K → WhirOtp.Memory
  gates : Fin K → WhirOtp.Memory

def BatchExtraction.Valid {K r m k : ℕ}
    (w : BatchExtraction K r m k) (st : GoldPbsBatchInstance K)
    (outs : GoldPbsBatchOutput K) : Prop :=
  (∀ g, WhirPbsRelation.Registered (w.circuits g) ((st.gate g).toClaim (outs g))) ∧
  ∀ g, WhirRadixRows.Valid (w.circuits g) (w.arithmetic g) (w.gates g)

theorem BatchExtraction.correct {K r m k : ℕ} {w : BatchExtraction K r m k}
    {st : GoldPbsBatchInstance K} {outs : GoldPbsBatchOutput K} (h : w.Valid st outs) :
    GoldPbsBatchCorrect K st outs :=
  (goldPbsBatch_circuit_sound h.2 h.1).1

/-- The compiler must supply a bound on accepted runs without a valid witness.
    This transfer allows the statement and claim to depend on the execution. -/
theorem protocol16_pq128_falseAcceptance_of_extraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K r m k : ℕ} (stmt : Ω → GoldPbsBatchInstance K) (outs : Ω → GoldPbsBatchOutput K)
    (accept : Ω → Prop) (extract : Ω → Option (BatchExtraction K r m k))
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {rounds t wFs wVc rMin : ℕ} (hK : K ≤ 1024) (hr : rounds ≤ 2 ^ 32) (hc : 227 ≤ rMin)
    (ht : t ≤ 2 ^ 64) (hf : wFs ≤ 2 ^ 64) (hv : wVc ≤ 2 ^ 64)
    (hExtract : μ {ω | accept ω ∧ ¬ ∃ w, extract ω = some w ∧
        w.Valid (stmt ω) (outs ω)} ≤ ENNReal.ofReal
      (pq128BcsError (prof.pq128RbrError K) suite.digestBits rounds t wFs wVc rMin : ℝ)) :
    μ {ω | accept ω ∧ ¬ GoldPbsBatchCorrect K (stmt ω) (outs ω)} ≤
      ENNReal.ofReal (↑((1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) : ℝ) := by
  obtain ⟨h0, he⟩ := prof.pq128RbrError_266 hK
  refine (measure_mono ?_).trans (hExtract.trans (ofReal_rat_le_of_le
    (Protocol16VirtualAndQromSecurity.bcsExtractionError_uniform suite hc hr h0 he ht hf hv
      (le_refl (2 ^ 64)) le_rfl le_rfl le_rfl)))
  rintro ω ⟨ha, hwrong⟩
  refine ⟨ha, ?_⟩
  rintro ⟨w, _, hw⟩
  exact hwrong (BatchExtraction.correct hw)

/-- B4 arithmetic at the larger horizon, with 512 rounds and the same verifier limits. -/
theorem protocol16_pq128_B4_full128horizon_qrom_bcs
    (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 128) (hwFs : wFs ≤ 2 ^ 128) (hwVc : wVc ≤ 2 ^ 128) :
    pq128BcsError
      (protocol16FusedBatchRbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size K)
      suite.digestBits 512 t wFs wVc ≤ (1 : ℚ) / ((2 ^ 5 : ℕ) : ℚ) := by
  rw [pqIndiffHashSuite_digestBits_512 suite]
  obtain ⟨h0, he⟩ := protocol16FusedBatch_PQ128_B4_rbr_270 hK
  refine (pq128BcsError_mono h0 he ht hwFs hwVc).trans ?_
  norm_num [pq128BcsError, bcsExtractionError, pqsrError2025_2166]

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
