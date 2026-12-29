module
public import FormalProof4FHE.HasteBoots.Protocol16VirtualAndQromSecurity

@[expose] public section

/-! Classical security experiments and conditional QROM bounds for **HasteBoots Protocol 17 (`--v17`)**:
1. **Non-Commutative Binary Strict-Inequality Prefix-Sum Identity (`gt(ι_s, i')`)**:
   Proves `prefixGt_matrix_identity` over ANY (possibly non-commutative!) ring `R` (modeling
   `Matrix (Fin W) (Fin W) F` in `snarks/src/packed_monomial/canonical.rs:prefix_gt_round_queries`):
   the `r` rank-1 matrix-pair queries `gtBitQuery r M b` sum to the exact evaluation of the
   strict prefix sum `prefix(T)[i] = ∑_{j < i} T[j]` at `M`.
2. **Virtual Prefix-Accumulator Exactness & Padded-Round Vanishing**:
   Eliminates the `ac[0]` commitment completely (`20 -> 19` Role-0 witness tables/gate,
   `66 -> 60` physical rows/gate at `lift_vars = 3`, `138 -> 120` upper bound) and deletes
   `VirtualCmuxProof` with ZERO algebraic relaxation (`ac0 0 = init`, `ac0 (i+1) = ac0 i + co2d i`,
   `ac0 R = finalAcc`, and `E i = 0` on all padded rounds `i ≥ R`).
3. **Constant-7-Stage Role-0 `BatchFold` (Independent of `K`), Classical-128 & Post-Quantum QROM**:
   Fuses cross-gate Prefix-Monomial ZeroCheck + shared final-accumulator sum check so Role-0
   `BatchFold` stays at a **constant 7 stages for ANY batch size `K ≥ 1`** (vs `5 * K + 3 = 83`
   stages in Protocol 16 at `K = 16`). Proves `protocol17RbrError ≤ protocol16FusedBatchRbrError`,
   yielding classical expected-work and numerical CMS and BCS bounds.
4. **Dependent Multi-Gate `WiredProgram` DAG Soundness (`--wired`)**:
   Formalizes causal topological DAGs of `K` TFHE PBS gates (`WiredDag`) opening the evaluation key
   once in a single fused Protocol-17 proof, and proves by strong induction that `GoldPbsBatchCorrect`
   plus output-wire binding implies exact deterministic circuit evaluation (`wiredDag_eval_sound`)
   and 128-bit `ExpectedWorkSecurity` (`protocol17Wired_expectedWorkSecurity_128`).
5. Proves the abstract vFHE union bound and checks arithmetic with an additive
   FHE correctness term. Applying these results requires a separate experiment mapping. -/

namespace FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity

open MeasureTheory ProbabilityTheory
open InputIndexedOracle NativeTranscript
open NativeFields (goldilocksModulus)
open WhirParameters WhirSoundness WhirPbsSoundness WhirRomSecurity LiftWhirAndGkr
open Protocol13NoPowSecurity (GoldPbsInstance GoldPbsOutput GoldPbsCorrect GoldPbsExtracts
  goldPbsExtracts_iff_correct goldPbs_circuit_sound)
open Protocol15BatchSecurity (epsBatchFoldSparse epsBatchFoldSparse_mono
  GoldPbsBatchInstance GoldPbsBatchOutput GoldPbsBatchCorrect GoldPbsBatchExtracts
  goldPbsBatchExtracts_eq_correct goldPbsBatch_circuit_sound calibrated_rbr_prefix_work_128)
open Protocol16VirtualAndQromSecurity (BatchExtraction Protocol16BlowupProfile pq128BcsError pq128BcsError_128
  epsHayateMultGkr lookupExtra hayateAlgebraicAllowance
  mainUnitColB4Schedule keyUnitColB4Schedule mainUnitColB8Schedule keyUnitColB8Schedule
  mainUnitColB2Schedule keyUnitColB2Schedule mainPq128B4Schedule keyPq128B4Schedule
  mainPq128B8Schedule keyPq128B8Schedule mainPq128B2Schedule keyPq128B2Schedule
  keyEtaLimit epsSharedKeyFold epsSharedKeyFold_mono protocol16FusedBatchRbrError
  protocol16FusedBatch_B4_rbr_129 protocol16FusedBatch_B8_rbr_129 protocol16FusedBatch_B2_rbr_129
  protocol16FusedBatch_PQ128_B4_rbr_270 protocol16FusedBatch_PQ128_B2_rbr_270
  protocol16FusedBatch_PQ128_B8_rbr_266 cmsQromSpongeForgingError classicalDigestForgingBound)

noncomputable section

/-! ### 1. Non-Commutative Binary Strict-Inequality Prefix-Sum Identity (`gt(ι_s, i')`) -/

/-- Non-commutative hypercube matrix-pair product `M_{r-1, i_{r-1}} * ... * M_{0, i_0}` over any
    (possibly non-commutative) ring `R`, directly modeling `Matrix (Fin W) (Fin W) F` in
    `snarks/src/packed_monomial/canonical.rs:prefix_gt_round_queries`. -/
def prodBit {R : Type*} [Ring R] : (r : ℕ) → (Fin r → R × R) → Fin (2 ^ r) → R
  | 0, _, _ => 1
  | r + 1, M, i =>
      let mHi := M (Fin.last r)
      let mLo : Fin r → R × R := fun t => M t.castSucc
      (if i.val < 2 ^ r then mHi.1 else mHi.2) *
        prodBit r mLo ⟨i.val % 2 ^ r, Nat.mod_lt _ (by positivity)⟩

/-- Evaluation of an `r`-bit round table `T : Fin (2^r) → R` at a rank-1 matrix-pair query `M`. -/
def evalCube {R : Type*} [Ring R] (r : ℕ) (M : Fin r → R × R) (T : Fin (2 ^ r) → R) : R :=
  ∑ i : Fin (2 ^ r), prodBit r M i * T i

/-- Bit-`b` strict-inequality query `gtBitQuery r M b` matching `prefix_gt_round_queries`:
    - `t < b`: `((M t).1 + (M t).2, (M t).1 + (M t).2)` (sums over `i_t ∈ {0, 1}` independently)
    - `t = b`: `((M t).2, 0)` (enforces `j_b = 0 < 1 = i_b`)
    - `t > b`: `M t` (enforces `j_t = i_t`). -/
def gtBitQuery {R : Type*} [Ring R] (r : ℕ) (M : Fin r → R × R) (b : Fin r) (t : Fin r) : R × R :=
  if t.val < b.val then ((M t).1 + (M t).2, (M t).1 + (M t).2)
  else if t.val = b.val then ((M t).2, 0)
  else M t

theorem sum_fin_two_pow_succ {R : Type*} [AddCommMonoid R] (r : ℕ)
    (f : Fin (2 ^ (r + 1)) → R) :
    ∑ i : Fin (2 ^ (r + 1)), f i =
      (∑ i : Fin (2 ^ r), f ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩) +
      (∑ i : Fin (2 ^ r), f ⟨2 ^ r + i.val, by have := i.isLt; rw [pow_succ]; omega⟩) := by
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, mul_two]
  let e : Fin (2 ^ r + 2 ^ r) ≃ Fin (2 ^ (r + 1)) := finCongr hpow.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  congr 1

theorem prodBit_dup_eq_sum {R : Type*} [Ring R] :
    ∀ (r : ℕ) (M : Fin r → R × R) (j : Fin (2 ^ r)),
      prodBit r (fun t => ((M t).1 + (M t).2, (M t).1 + (M t).2)) j =
        ∑ i : Fin (2 ^ r), prodBit r M i
  | 0, _, _ => by simp [prodBit]
  | r + 1, M, j => by
      let mHi := M (Fin.last r)
      let mLo : Fin r → R × R := fun t => M t.castSucc
      have hlhs :
          prodBit (r + 1) (fun t => ((M t).1 + (M t).2, (M t).1 + (M t).2)) j =
            (mHi.1 + mHi.2) *
              prodBit r (fun t => ((mLo t).1 + (mLo t).2, (mLo t).1 + (mLo t).2))
                ⟨j.val % 2 ^ r, Nat.mod_lt _ (by positivity)⟩ := by
        simp [prodBit, mHi, mLo]
      rw [hlhs, prodBit_dup_eq_sum r mLo, sum_fin_two_pow_succ]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : i.val % 2 ^ r = i.val := Nat.mod_eq_of_lt i.isLt
        simp [prodBit, mHi, mLo, i.isLt, hmod]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (2 ^ r + i.val < 2 ^ r) := by omega
        have hmod : (2 ^ r + i.val) % 2 ^ r = i.val := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
        simp [prodBit, mHi, mLo, hnot, hmod]

/-- **Exact Non-Commutative Binary Strict-Inequality Prefix-Sum Identity**:
    Over ANY ring `R` (not necessarily commutative — in particular `Matrix (Fin W) (Fin W) F`),
    the sum of the `r` rank-1 matrix-pair queries `gtBitQuery r M b` equals the exact evaluation
    of the strict prefix-sum table `prefix(T)[i] = ∑_{j < i} T[j]` at `M`. -/
theorem prefixGt_matrix_identity {R : Type*} [Ring R] :
    ∀ (r : ℕ) (M : Fin r → R × R) (T : Fin (2 ^ r) → R),
      ∑ b : Fin r, evalCube r (gtBitQuery r M b) T =
        ∑ i : Fin (2 ^ r), prodBit r M i *
          (∑ j : Fin (2 ^ r), if j.val < i.val then T j else 0)
  | 0, _, _ => by
      simp [evalCube, prodBit]
  | r + 1, M, T => by
      let mHi := M (Fin.last r)
      let mLo : Fin r → R × R := fun t => M t.castSucc
      let T0 : Fin (2 ^ r) → R := fun j => T ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩
      let T1 : Fin (2 ^ r) → R := fun j => T ⟨2 ^ r + j.val, by have := j.isLt; rw [pow_succ]; omega⟩
      rw [Fin.sum_univ_castSucc]
      -- Part A: lower bits `b : Fin r`
      have hcast :
          ∀ b : Fin r,
            evalCube (r + 1) (gtBitQuery (r + 1) M b.castSucc) T =
              mHi.1 * evalCube r (gtBitQuery r mLo b) T0 +
              mHi.2 * evalCube r (gtBitQuery r mLo b) T1 := by
        intro b
        unfold evalCube
        rw [sum_fin_two_pow_succ, Finset.mul_sum, Finset.mul_sum]
        have hhi : gtBitQuery (r + 1) M b.castSucc (Fin.last r) = mHi := by
          unfold gtBitQuery
          have h1 : ¬ ((Fin.last r).val < b.castSucc.val) := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          have h2 : ¬ ((Fin.last r).val = b.castSucc.val) := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          simp only [h1, h2, ↓reduceIte]
          rfl
        have hlo : (fun t : Fin r => gtBitQuery (r + 1) M b.castSucc t.castSucc) =
            gtBitQuery r mLo b := by
          funext t
          simp [gtBitQuery, mLo]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hmod : j.val % 2 ^ r = j.val := Nat.mod_eq_of_lt j.isLt
          have hstep : prodBit (r + 1) (gtBitQuery (r + 1) M b.castSucc)
              ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩ =
              mHi.1 * prodBit r (gtBitQuery r mLo b) j := by
            dsimp only [prodBit]
            rw [hhi, hlo]
            simp [j.isLt, hmod]
          rw [hstep, mul_assoc]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (2 ^ r + j.val < 2 ^ r) := by omega
          have hmod : (2 ^ r + j.val) % 2 ^ r = j.val := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
          have hstep : prodBit (r + 1) (gtBitQuery (r + 1) M b.castSucc)
              ⟨2 ^ r + j.val, by have := j.isLt; rw [pow_succ]; omega⟩ =
              mHi.2 * prodBit r (gtBitQuery r mLo b) j := by
            dsimp only [prodBit]
            rw [hhi, hlo]
            simp [hnot, hmod]
          rw [hstep, mul_assoc]
      have hPartA :
          ∑ b : Fin r, evalCube (r + 1) (gtBitQuery (r + 1) M b.castSucc) T =
            (∑ i : Fin (2 ^ r), (mHi.1 * prodBit r mLo i) *
              (∑ j : Fin (2 ^ r), if j.val < i.val then T0 j else 0)) +
            (∑ i : Fin (2 ^ r), (mHi.2 * prodBit r mLo i) *
              (∑ j : Fin (2 ^ r), if j.val < i.val then T1 j else 0)) := by
        simp_rw [hcast, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [prefixGt_matrix_identity r mLo T0, prefixGt_matrix_identity r mLo T1]
        simp_rw [Finset.mul_sum, mul_assoc]
      -- Part B: MSB `Fin.last r`
      have hPartB :
          evalCube (r + 1) (gtBitQuery (r + 1) M (Fin.last r)) T =
            ∑ i : Fin (2 ^ r), (mHi.2 * prodBit r mLo i) * (∑ j : Fin (2 ^ r), T0 j) := by
        unfold evalCube
        rw [sum_fin_two_pow_succ]
        have hhi : gtBitQuery (r + 1) M (Fin.last r) (Fin.last r) = (mHi.2, 0) := by
          unfold gtBitQuery
          simp [mHi]
        have hlo : (fun t : Fin r => gtBitQuery (r + 1) M (Fin.last r) t.castSucc) =
            (fun t => ((mLo t).1 + (mLo t).2, (mLo t).1 + (mLo t).2)) := by
          funext t
          unfold gtBitQuery
          have hlt : t.castSucc.val < (Fin.last r).val := by
            simp only [Fin.val_castSucc, Fin.val_last]; exact t.isLt
          simp only [hlt, ↓reduceIte]
          rfl
        have hupper :
            ∑ j : Fin (2 ^ r),
              prodBit (r + 1) (gtBitQuery (r + 1) M (Fin.last r))
                ⟨2 ^ r + j.val, by have := j.isLt; rw [pow_succ]; omega⟩ * T1 j = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hnot : ¬ (2 ^ r + j.val < 2 ^ r) := by omega
          dsimp only [prodBit]
          rw [hhi]
          simp [hnot]
        rw [hupper, add_zero]
        have hlower :
            ∑ j : Fin (2 ^ r),
              prodBit (r + 1) (gtBitQuery (r + 1) M (Fin.last r))
                ⟨j.val, by have := j.isLt; rw [pow_succ]; omega⟩ * T0 j =
              (mHi.2 * ∑ i : Fin (2 ^ r), prodBit r mLo i) * ∑ j : Fin (2 ^ r), T0 j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmod : j.val % 2 ^ r = j.val := Nat.mod_eq_of_lt j.isLt
          dsimp only [prodBit]
          rw [hhi, hlo]
          simp only [j.isLt, ↓reduceIte]
          have hdup := prodBit_dup_eq_sum r mLo ⟨j.val % 2 ^ r, Nat.mod_lt _ (by positivity)⟩
          rw [hdup]
        rw [hlower]
        have hinner : mHi.2 * ∑ i : Fin (2 ^ r), prodBit r mLo i =
            ∑ i : Fin (2 ^ r), mHi.2 * prodBit r mLo i := Finset.mul_sum _ _ _
        rw [hinner, Finset.sum_mul]
      -- Combine RHS
      rw [hPartA, hPartB]
      symm
      rw [sum_fin_two_pow_succ]
      have hrhs0 :
          ∑ i : Fin (2 ^ r),
            prodBit (r + 1) M ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩ *
              (∑ j : Fin (2 ^ (r + 1)), if j.val < i.val then T j else 0) =
            ∑ i : Fin (2 ^ r), (mHi.1 * prodBit r mLo i) *
              (∑ j : Fin (2 ^ r), if j.val < i.val then T0 j else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : i.val % 2 ^ r = i.val := Nat.mod_eq_of_lt i.isLt
        have hpb : prodBit (r + 1) M ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩ =
            mHi.1 * prodBit r mLo i := by
          simp [prodBit, mHi, mLo, i.isLt, hmod]
        rw [hpb, sum_fin_two_pow_succ]
        have hzero :
            ∑ j : Fin (2 ^ r), (if 2 ^ r + j.val < i.val then T1 j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hnot : ¬ (2 ^ r + j.val < i.val) := by omega
          simp [hnot]
        rw [hzero, add_zero]
      have hrhs1 :
          ∑ i : Fin (2 ^ r),
            prodBit (r + 1) M ⟨2 ^ r + i.val, by have := i.isLt; rw [pow_succ]; omega⟩ *
              (∑ j : Fin (2 ^ (r + 1)), if j.val < 2 ^ r + i.val then T j else 0) =
            (∑ i : Fin (2 ^ r), (mHi.2 * prodBit r mLo i) *
              (∑ j : Fin (2 ^ r), if j.val < i.val then T1 j else 0)) +
            (∑ i : Fin (2 ^ r), (mHi.2 * prodBit r mLo i) * (∑ j : Fin (2 ^ r), T0 j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (2 ^ r + i.val < 2 ^ r) := by omega
        have hmod : (2 ^ r + i.val) % 2 ^ r = i.val := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
        have hpb : prodBit (r + 1) M ⟨2 ^ r + i.val, by have := i.isLt; rw [pow_succ]; omega⟩ =
            mHi.2 * prodBit r mLo i := by
          simp [prodBit, mHi, mLo, hnot, hmod]
        rw [hpb, sum_fin_two_pow_succ]
        have hall :
            ∑ j : Fin (2 ^ r), (if j.val < 2 ^ r + i.val then T0 j else 0) =
              ∑ j : Fin (2 ^ r), T0 j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hlt : j.val < 2 ^ r + i.val := by omega
          simp [hlt]
        have hshift :
            ∑ j : Fin (2 ^ r), (if 2 ^ r + j.val < 2 ^ r + i.val then T1 j else 0) =
              ∑ j : Fin (2 ^ r), if j.val < i.val then T1 j else 0 := by
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [hall, hshift, mul_add, add_comm]
      rw [hrhs0, hrhs1, add_assoc]

/-! ### 2. Virtual Prefix-Accumulator Exactness & Padded-Round Vanishing -/

/-- Virtual prefix-sum accumulator `ac0[i] = init + ∑_{j < i} co2d[j]` requiring ZERO committed
    `ac[0]` witness table and ZERO `VirtualCmuxProof`. -/
def virtualPrefixAcc {R : Type*} [CommRing R] {M : ℕ}
    (init : R) (co2d : Fin M → R) (i : Fin M) : R :=
  init + ∑ j : Fin M, if j.val < i.val then co2d j else 0

/-- **Exact Algebraic Equivalence of Virtual Prefix-Sum Accumulator Elimination**:
    Whenever `co2d[j] = 0` on padded rounds `j ≥ R_active` (forced by `br_key[j] = 0` in Hadamard),
    `deltaPlan[i] = 0` on padded rounds `i ≥ R_active` (built into `Plan::delta_table`), and the
    single zero-proof-byte sum check `∑_{j < M} co2d[j] = finalAcc - init` holds:
    1. `ac0[0] = init` (exact Eq. 5),
    2. `ac0[i + 1] = ac0[i] + co2d[i]` for every `i + 1 < M` (exact Eq. 7),
    3. `ac0[R_active] = finalAcc` (exact Eq. 6),
    4. For every padded round `i ≥ R_active`, `ac0[i] * deltaPlan[i] - E[i] = 0 ↔ E[i] = 0`! -/
theorem prefixAcc_chain_unique_and_padded_vanish {R : Type*} [CommRing R] {M R_active : ℕ}
    (h0 : 0 < M) (hR : R_active < M)
    (init finalAcc : R) (co2d deltaPlan E : Fin M → R)
    (hcoPad : ∀ j : Fin M, R_active ≤ j.val → co2d j = 0)
    (hdeltaPad : ∀ i : Fin M, R_active ≤ i.val → deltaPlan i = 0)
    (hsum : ∑ j : Fin M, co2d j = finalAcc - init) :
    virtualPrefixAcc init co2d ⟨0, h0⟩ = init ∧
    (∀ (i : ℕ) (hi1 : i + 1 < M),
      virtualPrefixAcc init co2d ⟨i + 1, hi1⟩ =
        virtualPrefixAcc init co2d ⟨i, Nat.lt_of_succ_lt hi1⟩ +
        co2d ⟨i, Nat.lt_of_succ_lt hi1⟩) ∧
    virtualPrefixAcc init co2d ⟨R_active, hR⟩ = finalAcc ∧
    (∀ i : Fin M, R_active ≤ i.val →
      (virtualPrefixAcc init co2d i * deltaPlan i - E i = 0 ↔ E i = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold virtualPrefixAcc
    simp
  · intro i hi1
    unfold virtualPrefixAcc
    have hsplit :
        (∑ j : Fin M, if j.val < i + 1 then co2d j else 0) =
          (∑ j : Fin M, if j.val < i then co2d j else 0) +
          co2d ⟨i, Nat.lt_of_succ_lt hi1⟩ := by
      have heq :
          ∀ j : Fin M,
            (if j.val < i + 1 then co2d j else 0) =
              (if j.val < i then co2d j else 0) +
              (if j = ⟨i, Nat.lt_of_succ_lt hi1⟩ then co2d j else 0) := by
        intro j
        by_cases hlt : j.val < i
        · have hne : j ≠ ⟨i, Nat.lt_of_succ_lt hi1⟩ := by
            intro h; subst h; exact Nat.lt_irrefl _ hlt
          have hlt1 : j.val < i + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt1, hne]
        · by_cases heqj : j.val = i
          · have hjeq : j = ⟨i, Nat.lt_of_succ_lt hi1⟩ := Fin.ext heqj
            have hlt1 : j.val < i + 1 := by omega
            simp [hjeq]
          · have hne : j ≠ ⟨i, Nat.lt_of_succ_lt hi1⟩ := by
              intro h; exact heqj (congrArg Fin.val h)
            have hnot1 : ¬ (j.val < i + 1) := by omega
            simp [hlt, hnot1, hne]
      simp_rw [heq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit]
    ring
  · unfold virtualPrefixAcc
    have hEqSum :
        (∑ j : Fin M, if j.val < R_active then co2d j else 0) = ∑ j : Fin M, co2d j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hlt
      · rfl
      · exact (hcoPad j (Nat.le_of_not_lt hlt)).symm
    rw [hEqSum, hsum]
    ring
  · intro i hi
    rw [hdeltaPad i hi, mul_zero, zero_sub, neg_eq_zero]

/-! ### 3. Compacted Protocol-17 Slot Injectivity (`19 * K` Tables, Constant-7-Stage `BatchFold`)
    & End-to-End Classical-128 + Post-Quantum QROM PQ-128 Bounds -/

/-- Compacted `K`-gate Protocol-17 Role-0 witness slot index (`19 = 17 co + 2 borrows` per gate,
    down from `20` in Protocol 16 and `25` in Protocol 15 after eliminating `ac[0]`). -/
def role0PrefixWitnessSlot {K : ℕ} (g : Fin K) (slot : Fin 19) : Fin (19 * K) :=
  ⟨19 * g.val + slot.val, by omega⟩

theorem role0PrefixWitnessSlot_injective (K : ℕ) :
    Function.Injective (Function.uncurry (@role0PrefixWitnessSlot K)) := by
  rintro ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h
  simp only [Function.uncurry, role0PrefixWitnessSlot, Fin.mk.injEq] at h
  have hg : g₁.val = g₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  exact Prod.ext (Fin.ext hg) (Fin.ext hs)

/-- Exact Protocol-17 Role-0 witness table, physical row, and constant `BatchFold` stage reductions:
    - Role-0 witness tables/gate: `25 (v15) -> 20 (v16) -> 19 (v17)` (`16` half-dup `co`,
      `1` full `co[2d]`, `2` half-dup `borrows`, ZERO `ac[0..4]`, ZERO `in[0..2]`).
    - Role-0 physical rows/gate at `lift_vars = 3`: `90 (v15) -> 66 (v16) -> 60 (v17)`
      (`16*3 + 1*6 + 2*3 = 60`), and `120` upper bound across `lift_vars ∈ {2, 3}`.
    - Role-0 `BatchFold` stages: **CONSTANT `7`** (`1` Hadamard co + `1` shared `br_key` +
      `1` Fused GKR + `3` Fused Prefix-Monomial + `1` zero-byte Final-Acc sum) vs `5 * 16 + 3 = 83`
      in Protocol 16 at `K = 16`. -/
theorem protocol17_witness_row_and_stage_reduction :
    16 * 3 + 1 * 6 + 2 * 3 = 60 ∧
    60 ≤ 120 ∧
    66 - 60 = 6 ∧
    90 - 60 = 30 ∧
    20 - 19 = 1 ∧
    1 + 1 + 1 + 3 + 1 = 7 ∧
    5 * 16 + 3 = 83 := by
  decide

/-- Each gate contributes 18 duplicated tables and one full increment.
    The 16 full shared tables add 96 rows once for the entire batch. -/
theorem prefixBatchFold_rows (K : ℕ) :
    let half := (728 * 4 + 1023) / 1024
    let full := 2 * half
    (18 * half + full) * K + 16 * full = 60 * K + 96 ∧
    60 * K + 96 ≤ 120 * K + 192 := by
  dsimp
  omega

/-- Seven lifted stages in verifier order. The 728 active rotations occupy
    three of four rows in each half. Digits and borrow bits share their halves. -/
theorem prefixBatchFold_support (K : ℕ) :
    let half := (728 * 4 + 1023) / 1024
    let full := 2 * half
    (16 * half + full) * K + 16 * full + 18 * half * K + full * K +
      8 * half * K + 8 * half * K + full * K = 168 * K + 96 := by
  dsimp
  omega

/-- Modeled RBR error for `K`-gate Protocol 17 (`PROTOCOL_VERSION_GKR_PREFIX = 17`):
    - Cross-gate Fused Prefix-Monomial + algebraic PIOP (conservatively bounded by `K * hayateAlgebraicAllowance`)
    - `numTaus`-challenge Shared-Key Folded Hadamard + Product (`2 * epsSharedKeyFold`)
    - ONE cross-gate fused Role-0 `(31-var, 18-table)` + ONE Role-2 `(23-var, 13-table)` Multiplicative-GKR
    - Role-0 **CONSTANT-7-stage** `BatchFold` (`168 * K + 96` sparse support terms across all 7 stages)
      + Unit-Column LiftWHIR (at most `120 * K + 192` rows, `pow_bits = 0`)
    - Role-2 `PlainBatchFold` + Unit-Column WHIR (`26 * K + 13` tables, `pow_bits = 0`). -/
def protocol17RbrError (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize K : ℕ) : ℚ :=
  (K : ℚ) * hayateAlgebraicAllowance fieldSize +
    2 * epsSharedKeyFold numTaus K goldilocksPrime +
    epsHayateMultGkr 31 18 fieldSize +
    epsHayateMultGkr 23 13 fieldSize +
    (epsBatchFoldSparse (168 * K + 96) 18 fieldSize +
      step6PowLiftWhirRbrError round7AgreementUpper mainSched 0 (120 * K + 192) 0 (2 ^ 64) pcsWidth fieldSize +
      epsTwoRoundDeepOodZk2026_3053 mainSched.numVars mainSched.logBlowup 0 fieldSize) +
    (epsBatchFoldSparse (56 * K + 39) 11 fieldSize +
      (keyEtaLimit : ℚ) / fieldSize +
      step6PowMultiRootWhirRbrError round7AgreementUpper keySched 0 (26 * K + 13) (2 ^ 64) pcsWidth fieldSize)

theorem protocol17RbrError_le_protocol16 (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize K : ℕ) :
    protocol17RbrError mainSched keySched numTaus pcsWidth fieldSize K ≤
      protocol16FusedBatchRbrError mainSched keySched numTaus pcsWidth fieldSize K := by
  unfold protocol17RbrError protocol16FusedBatchRbrError step6PowLiftWhirRbrError
  have hbf : epsBatchFoldSparse (168 * K + 96) 18 fieldSize ≤
      epsBatchFoldSparse (320 * K + 96) 18 fieldSize :=
    epsBatchFoldSparse_mono (by omega) _ _
  have hrows : ((120 * K + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) ≤
      ((138 * K + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  linarith

theorem protocol17RbrError_mono_K (mainSched keySched : WhirSchedule)
    (numTaus pcsWidth fieldSize : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    protocol17RbrError mainSched keySched numTaus pcsWidth fieldSize K₁ ≤
      protocol17RbrError mainSched keySched numTaus pcsWidth fieldSize K₂ := by
  unfold protocol17RbrError step6PowLiftWhirRbrError step6PowMultiRootWhirRbrError
  have hpiop0 : 0 ≤ hayateAlgebraicAllowance fieldSize := by
    unfold hayateAlgebraicAllowance; positivity
  have h1 : (K₁ : ℚ) * hayateAlgebraicAllowance fieldSize ≤
      (K₂ : ℚ) * hayateAlgebraicAllowance fieldSize :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hpiop0
  have h2 : 2 * epsSharedKeyFold numTaus K₁ goldilocksPrime ≤
      2 * epsSharedKeyFold numTaus K₂ goldilocksPrime :=
    mul_le_mul_of_nonneg_left (epsSharedKeyFold_mono numTaus hK _) (by norm_num)
  have h3 : epsBatchFoldSparse (168 * K₁ + 96) 18 fieldSize ≤
      epsBatchFoldSparse (168 * K₂ + 96) 18 fieldSize :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h4 : ((120 * K₁ + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) ≤
      ((120 * K₂ + 192 + 2 : ℕ) : ℚ) / (fieldSize : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have h5 : epsBatchFoldSparse (56 * K₁ + 39) 11 fieldSize ≤
      epsBatchFoldSparse (56 * K₂ + 39) 11 fieldSize :=
    epsBatchFoldSparse_mono (by omega) _ _
  have h6 : ((26 * K₁ + 13 + 1 : ℕ) : ℚ) / (fieldSize : ℚ) ≤
      ((26 * K₂ + 13 + 1 : ℕ) : ℚ) / (fieldSize : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  linarith

def protocol17ClassicalRbrError (prof : Protocol16BlowupProfile) (K : ℕ) : ℚ :=
  protocol17RbrError prof.classicalSchedules.1 prof.classicalSchedules.2 3 4 goldExt4Size K

def protocol17Pq128RbrError (prof : Protocol16BlowupProfile) (K : ℕ) : ℚ :=
  protocol17RbrError prof.pq128Schedules.1 prof.pq128Schedules.2 6 8 goldExt6Size K

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem protocol17ClassicalRbrError_129
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol17ClassicalRbrError prof K ∧
    protocol17ClassicalRbrError prof K + WhirCandidateLedger.extra ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  have hle16 := protocol17RbrError_le_protocol16
    prof.classicalSchedules.1 prof.classicalSchedules.2 3 4 goldExt4Size K
  cases prof with
  | b2_unitCol =>
      dsimp only [protocol17ClassicalRbrError, Protocol16BlowupProfile.classicalSchedules] at *
      have h0 : 0 ≤ protocol17RbrError mainUnitColB2Schedule keyUnitColB2Schedule 3 4 goldExt4Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainUnitColB2Schedule, keyUnitColB2Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        (add_le_add_left hle16 _).trans (protocol16FusedBatch_B2_rbr_129 hK).2⟩
  | b4_unitCol =>
      dsimp only [protocol17ClassicalRbrError, Protocol16BlowupProfile.classicalSchedules] at *
      have h0 : 0 ≤ protocol17RbrError mainUnitColB4Schedule keyUnitColB4Schedule 3 4 goldExt4Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainUnitColB4Schedule, keyUnitColB4Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        (add_le_add_left hle16 _).trans (protocol16FusedBatch_B4_rbr_129 hK).2⟩
  | b8_unitCol =>
      dsimp only [protocol17ClassicalRbrError, Protocol16BlowupProfile.classicalSchedules] at *
      have h0 : 0 ≤ protocol17RbrError mainUnitColB8Schedule keyUnitColB8Schedule 3 4 goldExt4Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainUnitColB8Schedule, keyUnitColB8Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt4Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        (add_le_add_left hle16 _).trans (protocol16FusedBatch_B8_rbr_129 hK).2⟩

theorem protocol17Pq128RbrError_bounds
    (prof : Protocol16BlowupProfile) {K : ℕ} (hK : K ≤ 1024) :
    0 ≤ protocol17Pq128RbrError prof K ∧
    protocol17Pq128RbrError prof K ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by
  have hle16 := protocol17RbrError_le_protocol16
    prof.pq128Schedules.1 prof.pq128Schedules.2 6 8 goldExt6Size K
  have h270_266 : (1 : ℚ) / ((2 ^ 270 : ℕ) : ℚ) ≤ (1 : ℚ) / ((2 ^ 266 : ℕ) : ℚ) := by norm_num
  cases prof with
  | b2_unitCol =>
      dsimp only [protocol17Pq128RbrError, Protocol16BlowupProfile.pq128Schedules] at *
      have h0 : 0 ≤ protocol17RbrError mainPq128B2Schedule keyPq128B2Schedule 6 8 goldExt6Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainPq128B2Schedule, keyPq128B2Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        (hle16.trans (protocol16FusedBatch_PQ128_B2_rbr_270 hK).2).trans h270_266⟩
  | b4_unitCol =>
      dsimp only [protocol17Pq128RbrError, Protocol16BlowupProfile.pq128Schedules] at *
      have h0 : 0 ≤ protocol17RbrError mainPq128B4Schedule keyPq128B4Schedule 6 8 goldExt6Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainPq128B4Schedule, keyPq128B4Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        (hle16.trans (protocol16FusedBatch_PQ128_B4_rbr_270 hK).2).trans h270_266⟩
  | b8_unitCol =>
      dsimp only [protocol17Pq128RbrError, Protocol16BlowupProfile.pq128Schedules] at *
      have h0 : 0 ≤ protocol17RbrError mainPq128B8Schedule keyPq128B8Schedule 6 8 goldExt6Size 0 := by
        simp only [protocol17RbrError, epsSharedKeyFold, epsBatchFoldSparse,
          mainPq128B8Schedule, keyPq128B8Schedule, hayateAlgebraicAllowance, epsHayateMultGkr, lookupExtra,
          epsLogUpGkrSingle, step6PowLiftWhirRbrError, step6PowMultiRootWhirRbrError,
          step5PowWhirRbrError, round7AgreementUpper, errBeyondJohnson, bjAgreementUpper,
          oneMinusDeltaUpper, epsBjLiftDeepZk, epsTwoRoundDeepOodZk2026_3053, epsBatch,
          epsBjOod, epsBjShiftLin, bjListSize, keyEtaLimit, goldExt6Size, goldilocksPrime,
          WhirSchedule.numRounds, WhirSchedule.roundVars, WhirSchedule.roundLogInvRate,
          List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        norm_num
      exact ⟨h0.trans (protocol17RbrError_mono_K _ _ _ _ _ (Nat.zero_le K)),
        hle16.trans (protocol16FusedBatch_PQ128_B8_rbr_266 hK).2⟩

/-- Numerical check of the supplied CMS expression. -/
theorem protocol17_pq128_cms_qrom_security_128
    (prof : Protocol16BlowupProfile) {K Qq : ℕ} (hK : K ≤ 1024) (hQq : Qq ≤ 2 ^ 64) :
    cmsQromSpongeForgingError (protocol17Pq128RbrError prof K) 512 Qq ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  have hle16 : protocol17Pq128RbrError prof K ≤ prof.pq128RbrError K :=
    protocol17RbrError_le_protocol16 _ _ _ _ _ K
  have hmono :
      cmsQromSpongeForgingError (protocol17Pq128RbrError prof K) 512 Qq ≤
        cmsQromSpongeForgingError (prof.pq128RbrError K) 512 Qq := by
    unfold cmsQromSpongeForgingError
    gcongr
  exact hmono.trans
    (Protocol16VirtualAndQromSecurity.protocol16_pq128_cms_qrom_security_128 prof hK hQq)

/-- Theorem 11.3 arithmetic conditional on the RBR model and resource envelope. -/
theorem protocol17_pq128_adaptive_qrom_bcs_128
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64) :
    pq128BcsError (protocol17Pq128RbrError prof K) suite.digestBits 256 t wFs wVc ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  obtain ⟨h0, he⟩ := protocol17Pq128RbrError_bounds prof hK
  exact pq128BcsError_128 suite h0 he ht hwFs hwVc

/-! ### 4. Dependent Multi-Gate `WiredProgram` DAG Soundness (`--wired`) -/

/-- Causal wire reference inside a `K`-gate TFHE PBS DAG: either a program input `i < numInputs`
    or the output of an earlier gate `prev < g` (enforcing acyclicity by construction). -/
inductive CausalWireRef (numInputs g : ℕ) where
  | input (idx : Fin numInputs)
  | gate (prev : ℕ) (hlt : prev < g)

/-- A single gate inside a causal `K`-gate TFHE PBS DAG matching `snarks::classical::WiredProgram`:
    combines two causal wire ciphertexts into a `NativePBS.Inputs` pair and runs `CanonicalPBS`. -/
structure WiredPbsGate (numInputs g : ℕ) where
  combine : GoldPbsOutput → GoldPbsOutput → NativePBS.Inputs goldilocksModulus 728
  lhs : CausalWireRef numInputs g
  rhs : CausalWireRef numInputs g

/-- A `K`-gate dependent TFHE PBS program sharing ONE public evaluation key `key` and LUT `stride`,
    with `numInputs` encrypted inputs and `numOutputs` designated output gate indices. -/
structure WiredPbsDag (numInputs K numOutputs : ℕ) where
  stride : ℕ
  key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13
  gates : (g : Fin K) → WiredPbsGate numInputs g.val
  outputWire : Fin numOutputs → Fin K

/-- Resolve a causal wire reference using program inputs and earlier gate values. -/
def resolveCausalWire {numInputs K : ℕ}
    (inputs : Fin numInputs → GoldPbsOutput)
    (wires : Fin K → GoldPbsOutput)
    {g : ℕ} (hg : g < K) : CausalWireRef numInputs g → GoldPbsOutput
  | .input idx => inputs idx
  | .gate prev hlt => wires ⟨prev, Nat.lt_trans hlt hg⟩

/-- Batch of `K` resolved gate statements matching `validate_and_resolve_wired_statements`. -/
def WiredPbsDag.batchInstance {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput)
    (wires : Fin K → GoldPbsOutput) : GoldPbsBatchInstance K where
  stride := dag.stride
  key := dag.key
  inputs := fun g =>
    (dag.gates g).combine
      (resolveCausalWire inputs wires g.isLt (dag.gates g).lhs)
      (resolveCausalWire inputs wires g.isLt (dag.gates g).rhs)

/-- Exact deterministic canonical evaluation of wire `g` in a `WiredPbsDag` (by well-founded
    recursion on `g`), requiring ZERO prover witnesses and ZERO heuristics. -/
def WiredPbsDag.evalWireAux {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput)
    (g : ℕ) (hg : g < K) : GoldPbsOutput :=
  let gate := dag.gates ⟨g, hg⟩
  let lhsVal := match gate.lhs with
    | .input idx => inputs idx
    | .gate prev hlt => dag.evalWireAux inputs prev (Nat.lt_trans hlt hg)
  let rhsVal := match gate.rhs with
    | .input idx => inputs idx
    | .gate prev hlt => dag.evalWireAux inputs prev (Nat.lt_trans hlt hg)
  CanonicalPBS.evaluate 8 5 dag.stride (by decide) dag.key (gate.combine lhsVal rhsVal)
termination_by g

def WiredPbsDag.evalWire {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput)
    (g : Fin K) : GoldPbsOutput :=
  dag.evalWireAux inputs g.val g.isLt

def WiredPbsDag.evalOutputs {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput) : Fin numOutputs → GoldPbsOutput :=
  fun j => dag.evalWire inputs (dag.outputWire j)

theorem WiredPbsDag.evalWireAux_eq {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput)
    (g : ℕ) (hg : g < K) :
    dag.evalWireAux inputs g hg =
      let gate := dag.gates ⟨g, hg⟩
      CanonicalPBS.evaluate 8 5 dag.stride (by decide) dag.key
        (gate.combine
          (resolveCausalWire inputs (dag.evalWire inputs) hg gate.lhs)
          (resolveCausalWire inputs (dag.evalWire inputs) hg gate.rhs)) := by
  rw [WiredPbsDag.evalWireAux]
  dsimp only
  congr 1
  congr 1
  · cases (dag.gates ⟨g, hg⟩).lhs <;> rfl
  · cases (dag.gates ⟨g, hg⟩).rhs <;> rfl

/-- **Dependent Multi-Gate `WiredProgram` DAG Soundness (`wiredDag_eval_sound`)**:
    If a single fused Protocol-17 proof verifies `GoldPbsBatchCorrect K` on the resolved gate
    statements AND the verifier checks `claimedOuts j = wires (dag.outputWire j)` (exact check in
    `validate_and_resolve_wired_statements`), then EVERY intermediate wire and EVERY program output
    equals the exact deterministic canonical TFHE circuit evaluation `dag.evalOutputs inputs`! -/
theorem wiredDag_eval_sound {numInputs K numOutputs : ℕ}
    (dag : WiredPbsDag numInputs K numOutputs)
    (inputs : Fin numInputs → GoldPbsOutput)
    (wires : Fin K → GoldPbsOutput)
    (claimedOuts : Fin numOutputs → GoldPbsOutput)
    (hbatch : GoldPbsBatchCorrect K (dag.batchInstance inputs wires) wires)
    (houts : ∀ j : Fin numOutputs, claimedOuts j = wires (dag.outputWire j)) :
    (∀ g : Fin K, wires g = dag.evalWire inputs g) ∧
    claimedOuts = dag.evalOutputs inputs := by
  have hall : ∀ (g : ℕ) (hg : g < K), wires ⟨g, hg⟩ = dag.evalWire inputs ⟨g, hg⟩ := by
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
        intro hg
        have hgate : GoldPbsCorrect ((dag.batchInstance inputs wires).gate ⟨g, hg⟩)
            (wires ⟨g, hg⟩) := hbatch ⟨g, hg⟩
        have hres : ∀ ref : CausalWireRef numInputs g,
            resolveCausalWire inputs wires hg ref =
              resolveCausalWire inputs (dag.evalWire inputs) hg ref := by
          intro ref
          cases ref with
          | input idx => rfl
          | gate prev hlt => exact ih prev hlt (Nat.lt_trans hlt hg)
        change wires ⟨g, hg⟩ =
          CanonicalPBS.evaluate 8 5 dag.stride (by decide) dag.key
            ((dag.gates ⟨g, hg⟩).combine
              (resolveCausalWire inputs wires hg (dag.gates ⟨g, hg⟩).lhs)
              (resolveCausalWire inputs wires hg (dag.gates ⟨g, hg⟩).rhs)) at hgate
        rw [hgate, hres _, hres _]
        exact (dag.evalWireAux_eq inputs g hg).symm
  refine ⟨fun g => hall g.val g.isLt, ?_⟩
  funext j
  rw [houts j, hall (dag.outputWire j).val (dag.outputWire j).isLt]
  rfl

/-- Public wired-program statement `(dag, inputs)` and claimed outputs `Fin numOutputs → GoldPbsOutput`. -/
structure WiredStatement (numInputs K numOutputs : ℕ) where
  dag : WiredPbsDag numInputs K numOutputs
  inputs : Fin numInputs → GoldPbsOutput

def WiredCorrect {numInputs K numOutputs : ℕ}
    (st : WiredStatement numInputs K numOutputs)
    (outs : Fin numOutputs → GoldPbsOutput) : Prop :=
  outs = st.dag.evalOutputs st.inputs

/-- Protocol 17 without the wiring wrapper, as used in the two-gate benchmark.
    The batch and its claimed ciphertexts may both be chosen during the run. -/
theorem protocol17_pq128_batch_of_extraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K r m k : ℕ} (stmt : Ω → GoldPbsBatchInstance K) (outs : Ω → GoldPbsBatchOutput K)
    (accept : Ω → Prop) (extract : Ω → Option (BatchExtraction K r m k))
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {rounds t wFs wVc rMin : ℕ} (hK : K ≤ 1024) (hr : rounds ≤ 2 ^ 32) (hc : 227 ≤ rMin)
    (ht : t ≤ 2 ^ 64) (hf : wFs ≤ 2 ^ 64) (hv : wVc ≤ 2 ^ 64)
    (hExtract : μ {ω | accept ω ∧ ¬ ∃ w, extract ω = some w ∧
        w.Valid (stmt ω) (outs ω)} ≤ ENNReal.ofReal
      (pq128BcsError (protocol17Pq128RbrError prof K) suite.digestBits rounds t wFs wVc rMin : ℝ)) :
    μ {ω | accept ω ∧ ¬ GoldPbsBatchCorrect K (stmt ω) (outs ω)} ≤
      ENNReal.ofReal (↑((1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) : ℝ) := by
  obtain ⟨h0, he⟩ := protocol17Pq128RbrError_bounds prof hK
  refine (measure_mono ?_).trans (hExtract.trans (ofReal_rat_le_of_le
    (Protocol16VirtualAndQromSecurity.bcsExtractionError_uniform suite hc hr h0 he ht hf hv
      (le_refl (2 ^ 64)) le_rfl le_rfl le_rfl)))
  rintro ω ⟨ha, hwrong⟩
  refine ⟨ha, ?_⟩
  rintro ⟨w, _, hw⟩
  exact hwrong (BatchExtraction.correct hw)

/-- The typed counterpart of verify_wired_v17_with_hash after dimension
    and index validation. The wire vector is part of the submitted proof.
    The verifier compares every declared output before running the batch check. -/
def WiredStatement.accepts {I K O : ℕ} (s : WiredStatement I K O)
    (wires : GoldPbsBatchOutput K) (outs : Fin O → GoldPbsOutput)
    (verify : GoldPbsBatchInstance K → GoldPbsBatchOutput K → Prop) : Prop :=
  K ≠ 0 ∧ (∀ j, outs j = wires (s.dag.outputWire j)) ∧
    verify (s.dag.batchInstance s.inputs wires) wires

/-- A single batch error covers all intermediate wires and all designated
    outputs, including repeated output indices. No extraction of wires is needed. -/
theorem wired_acceptance_reduction {I K O : ℕ} {s : WiredStatement I K O}
    {wires : GoldPbsBatchOutput K} {outs : Fin O → GoldPbsOutput}
    {verify : GoldPbsBatchInstance K → GoldPbsBatchOutput K → Prop}
    (ha : s.accepts wires outs verify)
    (bad : wires ≠ s.dag.evalWire s.inputs ∨ ¬ WiredCorrect s outs) :
    verify (s.dag.batchInstance s.inputs wires) wires ∧
      ¬ GoldPbsBatchCorrect K (s.dag.batchInstance s.inputs wires) wires := by
  refine ⟨ha.2.2, fun hb => ?_⟩
  obtain ⟨hw, ho⟩ := wiredDag_eval_sound s.dag s.inputs wires outs hb ha.2.1
  exact bad.elim (fun h => h (funext hw)) (fun h => h ho)

/-- A decryption predicate can express joint equality of all decrypted outputs
    with the intended plaintext computation. Charge its failure on the canonical
    evaluation only. The batch extraction premise concerns just the inner proof. -/
theorem protocol17_pq128_wired_of_batch
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {I K O r m k : ℕ} (stmt : Ω → WiredStatement I K O)
    (wires : Ω → GoldPbsBatchOutput K) (outs : Ω → Fin O → GoldPbsOutput)
    (verify : Ω → GoldPbsBatchInstance K → GoldPbsBatchOutput K → Prop)
    (extract : Ω → Option (BatchExtraction K r m k))
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {rounds t wFs wVc rMin : ℕ} (hK : K ≤ 1024) (hr : rounds ≤ 2 ^ 32) (hc : 227 ≤ rMin)
    (ht : t ≤ 2 ^ 64) (hf : wFs ≤ 2 ^ 64) (hv : wVc ≤ 2 ^ 64)
    (hExtract : μ {ω | let b := (stmt ω).dag.batchInstance (stmt ω).inputs (wires ω)
        verify ω b (wires ω) ∧ ¬ ∃ w, extract ω = some w ∧ w.Valid b (wires ω)} ≤
      ENNReal.ofReal
        (pq128BcsError (protocol17Pq128RbrError prof K) suite.digestBits rounds t wFs wVc rMin : ℝ))
    (good : Ω → (Fin O → GoldPbsOutput) → Prop) :
    let accepted := fun ω => (stmt ω).accepts (wires ω) (outs ω) (verify ω)
    let bound := ENNReal.ofReal (↑((1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) : ℝ)
    μ {ω | accepted ω ∧ (wires ω ≠ (stmt ω).dag.evalWire (stmt ω).inputs ∨
        ¬ WiredCorrect (stmt ω) (outs ω))} ≤ bound ∧
    μ {ω | accepted ω ∧ ¬ good ω (outs ω)} ≤
      bound + μ {ω | ¬ good ω ((stmt ω).dag.evalOutputs (stmt ω).inputs)} := by
  intro accepted bound
  let batch := fun ω => (stmt ω).dag.batchInstance (stmt ω).inputs (wires ω)
  have hb := protocol17_pq128_batch_of_extraction μ batch wires
    (fun ω => verify ω (batch ω) (wires ω)) extract prof suite hK hr hc ht hf hv hExtract
  have integrity := (measure_mono (Set.ofPred_subset_ofPred.mpr
    (fun ω (h : accepted ω ∧ (wires ω ≠ (stmt ω).dag.evalWire (stmt ω).inputs ∨
      ¬ WiredCorrect (stmt ω) (outs ω))) => wired_acceptance_reduction h.1 h.2))).trans hb
  refine ⟨integrity, (measure_mono ?_).trans
    ((measure_union_le _ _).trans (add_le_add_left integrity _))⟩
  rintro ω ⟨ha, hbad⟩
  by_cases h : WiredCorrect (stmt ω) (outs ω)
  · right
    exact fun hg => hbad (h.symm ▸ hg)
  · exact Or.inl ⟨ha, Or.inr h⟩

/-- An extracted witness includes the intermediate ciphertexts. Registration binds
    every circuit to the same statement and the resolved earlier wires. -/
structure WiredExtraction (K r m k : ℕ) extends BatchExtraction K r m k where
  wires : Fin K → GoldPbsOutput

def WiredExtraction.Valid {numInputs K numOutputs r m k : ℕ}
    (w : WiredExtraction K r m k) (st : WiredStatement numInputs K numOutputs)
    (outs : Fin numOutputs → GoldPbsOutput) : Prop :=
  (∀ j, outs j = w.wires (st.dag.outputWire j)) ∧
  w.toBatchExtraction.Valid (st.dag.batchInstance st.inputs w.wires) w.wires

theorem WiredExtraction.correct {numInputs K numOutputs r m k : ℕ}
    {w : WiredExtraction K r m k} {st : WiredStatement numInputs K numOutputs}
    {outs : Fin numOutputs → GoldPbsOutput} (h : w.Valid st outs) :
    WiredCorrect st outs := by
  exact (wiredDag_eval_sound st.dag st.inputs w.wires outs (BatchExtraction.correct h.2) h.1).2

/-- Conditional transfer from a bound on failed extraction to false acceptance.
    All public values and the optional extractor output may depend on the run.
    The extraction probability premise must be supplied by the compiler reduction. -/
theorem protocol17_pq128_falseAcceptance_of_extraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {numInputs K numOutputs r m k : ℕ}
    (stmt : Ω → WiredStatement numInputs K numOutputs)
    (outs : Ω → Fin numOutputs → GoldPbsOutput)
    (accept : Ω → Prop) (extract : Ω → Option (WiredExtraction K r m k))
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {rounds t wFs wVc rMin : ℕ} (hK : K ≤ 1024) (hr : rounds ≤ 2 ^ 32) (hc : 227 ≤ rMin)
    (ht : t ≤ 2 ^ 64) (hf : wFs ≤ 2 ^ 64) (hv : wVc ≤ 2 ^ 64)
    (hExtract : μ {ω | accept ω ∧ ¬ ∃ w, extract ω = some w ∧
        w.Valid (stmt ω) (outs ω)} ≤ ENNReal.ofReal
      (pq128BcsError (protocol17Pq128RbrError prof K) suite.digestBits rounds t wFs wVc rMin : ℝ)) :
    μ {ω | accept ω ∧ ¬ WiredCorrect (stmt ω) (outs ω)} ≤
      ENNReal.ofReal (↑((1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ)) : ℝ) := by
  obtain ⟨h0, he⟩ := protocol17Pq128RbrError_bounds prof hK
  refine (measure_mono ?_).trans (hExtract.trans (ofReal_rat_le_of_le
    (Protocol16VirtualAndQromSecurity.bcsExtractionError_uniform suite hc hr h0 he ht hf hv
      (le_refl (2 ^ 64)) le_rfl le_rfl le_rfl)))
  rintro ω ⟨ha, hwrong⟩
  refine ⟨ha, ?_⟩
  rintro ⟨w, _, hw⟩
  exact hwrong (WiredExtraction.correct hw)

/-- One submission with a tape-fixed statement, wires, output and work budget.
    Oracle commands may depend on prior answers. Local transition checks are required. -/
structure Protocol17WiredAdversary (prof : Protocol16BlowupProfile)
    (numInputs K numOutputs : ℕ) (Tape S : Type) [MeasurableSpace Tape] where
  coins : Measure Tape
  coinsProb : IsProbabilityMeasure coins
  budget : Tape → ℕ
  stmtOf : Tape → WiredStatement numInputs K numOutputs
  wiresOf : Tape → Fin K → GoldPbsOutput
  claimedOf : Tape → Fin numOutputs → GoldPbsOutput
  outputWireCheck : ∀ t (j : Fin numOutputs),
    claimedOf t j = wiresOf t ((stmtOf t).dag.outputWire j)
  r : ℕ
  m : ℕ
  k : ℕ
  circuitsOf : Tape → Fin K → WhirGateLayout.Circuit r m k
  registered : ∀ t (g : Fin K),
    WhirPbsRelation.Registered (circuitsOf t g)
      ((((stmtOf t).dag.batchInstance (stmtOf t).inputs (wiresOf t)).gate g).toClaim (wiresOf t g))
  step : S → OracleMachine.Command S Bool
  init : Tape → S
  good : S → Prop
  initialWitness : ∀ t, good (init t) →
    ∃ aWit gWit : Fin K → WhirOtp.Memory,
      ∀ g : Fin K, WhirRadixRows.Valid (circuitsOf t g) (aWit g) (gWit g)
  noImmediate : ∀ t, step (init t) ≠ .done true
  stepChecks : ∀ t, ¬ WiredCorrect (stmtOf t) (claimedOf t) →
    WhirMachinePrefixes.Checks step good (fun _ : Unit => init t)
      (budget t) (protocol17ClassicalRbrError prof K)

attribute [instance] Protocol17WiredAdversary.coinsProb

local instance {numInputs K numOutputs : ℕ} :
    MeasurableSpace (Option (SecurityExperiment.Event
      (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput))) := ⊤
local instance {numInputs K numOutputs : ℕ} :
    MeasurableSpace (SecurityExperiment.History
      (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput)) :=
  MeasurableSpace.pi

open scoped Classical

def protocol17WiredHistory {prof : Protocol16BlowupProfile} {numInputs K numOutputs : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol17WiredAdversary prof numInputs K numOutputs Tape S) (tw : Tape × World) :
    SecurityExperiment.History
      (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput)
  | 0 =>
      let prim : SecurityExperiment.PrimitiveWork := ⟨0, 0, 0⟩
      some (.work .attacker ⟨prim, 0, 0, adv.budget tw.1⟩)
  | 1 =>
      let acc := decide
        ((WhirMachinePrefixes.past adv.step (adv.init tw.1) (adv.budget tw.1) tw.2).run.1 =
          .inr true)
      some (.submission (adv.stmtOf tw.1) (adv.claimedOf tw.1) acc)
  | _ + 2 => none

theorem protocol17WiredAccepted_measurable {prof : Protocol16BlowupProfile}
    {numInputs K numOutputs : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol17WiredAdversary prof numInputs K numOutputs Tape S) (t : Tape) :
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

theorem protocol17WiredHistory_measurable {prof : Protocol16BlowupProfile}
    {numInputs K numOutputs : ℕ} {Tape S : Type}
    [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape]
    (adv : Protocol17WiredAdversary prof numInputs K numOutputs Tape S) :
    Measurable (protocol17WiredHistory adv) := by
  refine Measurable.of_eval fun n => ?_
  rcases n with _ | _ | n
  · have h0 : Measurable (fun t : Tape =>
        (some (.work .attacker ⟨⟨0, 0, 0⟩, 0, 0, adv.budget t⟩) :
          Option (SecurityExperiment.Event
            (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput)))) :=
      Measurable.of_discrete
    exact h0.comp measurable_fst
  · intro U _
    have hsplit :
        (fun tw : Tape × World => protocol17WiredHistory adv tw 1) ⁻¹' U =
        ⋃ t : Tape,
          ({t} ×ˢ (if (some (.submission (adv.stmtOf t) (adv.claimedOf t) true) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}
            else ∅)) ∪
          ({t} ×ˢ (if (some (.submission (adv.stmtOf t) (adv.claimedOf t) false) ∈ U) then
              {w : World |
                (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true}ᶜ
            else ∅)) := by
      ext ⟨t, w⟩
      simp only [protocol17WiredHistory, Set.mem_preimage, Set.mem_iUnion, Set.mem_union,
        Set.mem_prod, Set.mem_singleton_iff]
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
      · exact protocol17WiredAccepted_measurable adv t
      · exact MeasurableSet.empty
    · refine (measurableSet_singleton t).prod ?_
      split_ifs
      · exact (protocol17WiredAccepted_measurable adv t).compl
      · exact MeasurableSet.empty
  · exact measurable_const

def protocol17WiredExperiment {prof : Protocol16BlowupProfile} {numInputs K numOutputs : ℕ}
    {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol17WiredAdversary prof numInputs K numOutputs Tape S) :
    Measure (SecurityExperiment.History
      (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput)) :=
  (adv.coins.prod law).map (protocol17WiredHistory adv)

theorem protocol17WiredHistory_totalSteps {prof : Protocol16BlowupProfile}
    {numInputs K numOutputs : ℕ} {Tape S : Type} [MeasurableSpace Tape]
    (adv : Protocol17WiredAdversary prof numInputs K numOutputs Tape S) (tw : Tape × World) :
    SecurityExperiment.totalSteps .attacker (protocol17WiredHistory adv tw) =
      (adv.budget tw.1 : ENNReal) := by
  apply le_antisymm
  · apply iSup_le
    intro depth
    rcases depth with _ | _ | depth
    · simp [SecurityExperiment.prefixSteps]
    · simp [SecurityExperiment.prefixSteps, protocol17WiredHistory, SecurityExperiment.eventSteps]
    · have hsum :
          SecurityExperiment.prefixSteps .attacker (protocol17WiredHistory adv tw) (depth + 2) =
            adv.budget tw.1 := by
        unfold SecurityExperiment.prefixSteps
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero :
            ∑ k ∈ Finset.range depth,
              (protocol17WiredHistory adv tw (k + 1 + 1)).elim 0
                (SecurityExperiment.eventSteps .attacker) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rfl
        rw [hzero]
        simp [protocol17WiredHistory, SecurityExperiment.eventSteps]
      rw [hsum]
  · refine le_trans ?_ (le_iSup (fun d =>
      (SecurityExperiment.prefixSteps .attacker (protocol17WiredHistory adv tw) d : ENNReal)) 1)
    simp [SecurityExperiment.prefixSteps, protocol17WiredHistory, SecurityExperiment.eventSteps]

/-- **Full 128-Bit `SecurityExperiment.ExpectedWorkSecurity` Theorem for Dependent `WiredProgram`
    Multi-Gate TFHE DAGs (`Protocol 17 --v17 --wired`, `1 ≤ K ≤ 1024`, `B ∈ {2, 4, 8}`,
    `pow_bits = 0`, 512-bit `SHAKE256-512`)**:
    Opening the shared evaluation key ONCE in a single constant-7-stage `BatchFold` proof achieves
    full 128-bit expected-work soundness for the entire dependent TFHE circuit! -/
theorem protocol17Wired_expectedWorkSecurity_128
    (prof : Protocol16BlowupProfile) {numInputs K numOutputs : ℕ} (hK : K ≤ 1024)
    (Tape S : Type) [MeasurableSpace Tape] [Countable Tape] [MeasurableSingletonClass Tape] :
    SecurityExperiment.ExpectedWorkSecurity
      (Protocol17WiredAdversary prof numInputs K numOutputs Tape S)
      protocol17WiredExperiment WiredCorrect 128 := by
  intro adv
  obtain ⟨heps0, heps129_extra⟩ := protocol17ClassicalRbrError_129 prof hK
  have hExtra : (0 : ℚ) ≤ WhirCandidateLedger.extra := by
    unfold WhirCandidateLedger.extra; positivity
  have heps129 : protocol17ClassicalRbrError prof K ≤ (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
    linarith
  have hmeas := protocol17WiredHistory_measurable adv
  unfold SecurityExperiment.falseAcceptance SecurityExperiment.expectedAttackerWork
    protocol17WiredExperiment
  rw [Measure.map_apply hmeas (UnboundedHistorySecurity.historyBad_measurable WiredCorrect),
    lintegral_map (by
      change Measurable
        (fun h : SecurityExperiment.History
            (WiredStatement numInputs K numOutputs) (Fin numOutputs → GoldPbsOutput) =>
          ⨆ depth, (SecurityExperiment.prefixSteps .attacker h depth : ENNReal))
      exact Measurable.iSup (UnboundedHistorySecurity.prefixWork_measurable .attacker)) hmeas]
  simp_rw [protocol17WiredHistory_totalSteps]
  let badSet : Set (Tape × World) :=
    protocol17WiredHistory adv ⁻¹' {h | SecurityExperiment.HistoryBad WiredCorrect h}
  have hbadMeas : MeasurableSet badSet :=
    (UnboundedHistorySecurity.historyBad_measurable WiredCorrect).preimage hmeas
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
  by_cases hcorr : WiredCorrect (adv.stmtOf t) (adv.claimedOf t)
  · have hempty : Prod.mk t ⁻¹' badSet = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨time, inst, outs, hsub, hfalse⟩ := hw
      rcases time with _ | _ | time
      · simp [protocol17WiredHistory] at hsub
      · simp only [protocol17WiredHistory, Option.some.injEq,
          SecurityExperiment.Event.submission.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, _⟩
        exact hfalse hcorr
      · simp [protocol17WiredHistory] at hsub
    rw [hempty, measure_empty, mul_zero]
    exact bot_le
  · have hinitNotGood : ¬ adv.good (adv.init t) := by
      intro hgood
      obtain ⟨aWit, gWit, hval⟩ := adv.initialWitness t hgood
      have hbatch :
          GoldPbsBatchCorrect K
            ((adv.stmtOf t).dag.batchInstance (adv.stmtOf t).inputs (adv.wiresOf t))
            (adv.wiresOf t) :=
        (goldPbsBatch_circuit_sound hval (adv.registered t)).1
      exact hcorr (wiredDag_eval_sound (adv.stmtOf t).dag (adv.stmtOf t).inputs
        (adv.wiresOf t) (adv.claimedOf t) hbatch (adv.outputWireCheck t)).2
    have hsub :
        Prod.mk t ⁻¹' badSet ⊆
        {w : World |
          (WhirMachinePrefixes.past adv.step (adv.init t) (adv.budget t) w).run.1 = .inr true} := by
      intro w hw
      obtain ⟨time, inst, outs, hsub, _⟩ := hw
      rcases time with _ | _ | time
      · simp [protocol17WiredHistory] at hsub
      · simp only [protocol17WiredHistory, Option.some.injEq,
          SecurityExperiment.Event.submission.injEq, decide_eq_true_eq] at hsub
        exact hsub.2.2
      · simp [protocol17WiredHistory] at hsub
    have hunit := calibrated_rbr_prefix_work_128
      (protocol17ClassicalRbrError prof K) heps0 heps129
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

/-! ### 5. Cryptographic `vFHE` Security (`Exp-Sound_vFHE` & Theorem 3, Zero-Heuristic `ε_relax = 0`) -/

/-- Abstract Verifiable FHE (`vFHE`) scheme (Auditorus §3, Definitions 10 & 14) with deterministic
    exact homomorphic evaluation `eval`, decryption `dec`, cleartext semantics `plainEval`, and
    public verification `verify`. -/
structure VfheScheme (Sk Evk Prog Msg Ct Proof : Type*) where
  eval : Evk → Prog → Ct → Ct
  dec : Sk → Ct → Msg
  plainEval : Prog → Msg → Msg
  verify : Evk → Prog → Ct → Ct → Proof → Bool

/-- Outcome of an execution of `Exp-Sound_vFHE` (Auditorus Def. 14). -/
structure VfheRun (Sk Evk Prog Msg Ct Proof : Type*) where
  sk : Sk
  evk : Evk
  prog : Prog
  mIn : Msg
  ctIn : Ct
  ctOut : Ct
  proof : Proof

/-- `Exp-Sound_vFHE` winning event: verifier accepts `(prog, ctIn, ctOut, proof)` on a valid
    encryption `dec sk ctIn = mIn`, yet `dec sk ctOut ≠ plainEval prog mIn`. -/
def VfheSoundnessFail {Sk Evk Prog Msg Ct Proof : Type*}
    (S : VfheScheme Sk Evk Prog Msg Ct Proof) (run : VfheRun Sk Evk Prog Msg Ct Proof) : Prop :=
  S.verify run.evk run.prog run.ctIn run.ctOut run.proof = true ∧
  S.dec run.sk run.ctIn = run.mIn ∧
  S.dec run.sk run.ctOut ≠ S.plainEval run.prog run.mIn

/-- Proof-system forgery event (violation of exact deterministic evaluation soundness):
    verifier accepts a ciphertext `ctOut` differing from the exact canonical `S.eval`. -/
def VfheProofForge {Sk Evk Prog Msg Ct Proof : Type*}
    (S : VfheScheme Sk Evk Prog Msg Ct Proof) (run : VfheRun Sk Evk Prog Msg Ct Proof) : Prop :=
  S.verify run.evk run.prog run.ctIn run.ctOut run.proof = true ∧
  run.ctOut ≠ S.eval run.evk run.prog run.ctIn

/-- Honest FHE decryption-error event on exact deterministic evaluation (ZERO relaxation /
    ZERO failure-boosting amplification from the proof system!). -/
def VfheHonestCorrFail {Sk Evk Prog Msg Ct Proof : Type*}
    (S : VfheScheme Sk Evk Prog Msg Ct Proof) (run : VfheRun Sk Evk Prog Msg Ct Proof) : Prop :=
  S.dec run.sk run.ctIn = run.mIn ∧
  S.dec run.sk (S.eval run.evk run.prog run.ctIn) ≠ S.plainEval run.prog run.mIn

theorem vfhe_soundnessFail_subset_union {Sk Evk Prog Msg Ct Proof : Type*}
    (S : VfheScheme Sk Evk Prog Msg Ct Proof) {Ω : Type*}
    (run : Ω → VfheRun Sk Evk Prog Msg Ct Proof) :
    {ω | VfheSoundnessFail S (run ω)} ⊆
      {ω | VfheProofForge S (run ω)} ∪ {ω | VfheHonestCorrFail S (run ω)} := by
  intro ω ⟨hver, hdecIn, hbadOut⟩
  by_cases heq : (run ω).ctOut = S.eval (run ω).evk (run ω).prog (run ω).ctIn
  · right
    refine ⟨hdecIn, ?_⟩
    rwa [← heq]
  · left
    exact ⟨hver, heq⟩

/-- **Auditorus §3 Theorem 3 (Measure-Theoretic `vFHE` Soundness Reduction)**:
    For ANY probability space `(Ω, μ)` and ANY `vFHE` scheme with exact deterministic evaluation:
    `μ(Exp-Sound_vFHE) ≤ μ(ProofForge) + μ(HonestFheCorrFail)`.
    Unlike lattice-PCS `vFHE` (which suffers failure boosting from `ℓ_2`-relaxed extraction),
    exact-canonical `vFHE` adds **ZERO** decryption-error amplification (`ε_relax = 0`)! -/
theorem vfhe_soundness_measure_union_bound {Sk Evk Prog Msg Ct Proof : Type*}
    (S : VfheScheme Sk Evk Prog Msg Ct Proof)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (run : Ω → VfheRun Sk Evk Prog Msg Ct Proof) :
    μ {ω | VfheSoundnessFail S (run ω)} ≤
      μ {ω | VfheProofForge S (run ω)} + μ {ω | VfheHonestCorrFail S (run ω)} :=
  (measure_mono (vfhe_soundnessFail_subset_union S run)).trans (measure_union_le _ _)

/-- Arithmetic with a common additive correctness term. -/
theorem protocol17_vfhe_zeroHeuristic_soundness
    (prof : Protocol16BlowupProfile) (suite : PqIndiffHashSuite2026_128)
    {K t wFs wVc : ℕ} (hK : K ≤ 1024)
    (ht : t ≤ 2 ^ 64) (hwFs : wFs ≤ 2 ^ 64) (hwVc : wVc ≤ 2 ^ 64)
    (epsFheCorr : ℚ) :
    pq128BcsError (protocol17Pq128RbrError prof K) suite.digestBits 256 t wFs wVc + epsFheCorr ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) + epsFheCorr ∧
    cmsQromSpongeForgingError (protocol17Pq128RbrError prof K) 512 t + epsFheCorr ≤
      (1 : ℚ) / ((2 ^ 128 : ℕ) : ℚ) + epsFheCorr ∧
    (∀ Qc : ℕ, Qc ≤ 2 ^ 127 →
      classicalDigestForgingBound (protocol17ClassicalRbrError prof K) 256 Qc + epsFheCorr ≤
        (Qc : ℚ) / ((2 ^ 128 : ℕ) : ℚ) + epsFheCorr) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := protocol17_pq128_adaptive_qrom_bcs_128 prof suite hK ht hwFs hwVc
    linarith
  · have h := protocol17_pq128_cms_qrom_security_128 prof hK ht
    linarith
  · intro Qc hQc
    have hle16 : protocol17ClassicalRbrError prof K ≤ prof.classicalRbrError K :=
      protocol17RbrError_le_protocol16 _ _ _ _ _ K
    have hmono :
        classicalDigestForgingBound (protocol17ClassicalRbrError prof K) 256 Qc ≤
          classicalDigestForgingBound (prof.classicalRbrError K) 256 Qc := by
      unfold classicalDigestForgingBound
      have hq0 : (0 : ℚ) ≤ (Qc : ℚ) := Nat.cast_nonneg Qc
      have hmul := mul_le_mul_of_nonneg_left hle16 hq0
      linarith
    have h16 := (Protocol16VirtualAndQromSecurity.protocol16_classical_digest256_security_128
      prof hK).2.2 Qc hQc
    linarith

end

end FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity
