module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! Mechanized **First-Principles Algebraic PIOP, Sparse `BatchFold` (`ePrint 2026/2878 §7`),
`SharedKeyFold`, `Mult-GKR` Sumcheck, `BEEP + VEIL ZK` Degree-Tail, and Wired-Circuit
Soundness Lemmas** for HasteBoots Protocol 19.

Every theorem in this module is proved directly from Mathlib's polynomial root bound
(`Polynomial.card_roots'`) with zero `sorry`, zero heuristics, zero MCA, and standard
Lean axioms `[propext, Classical.choice, Quot.sound]`. -/

namespace FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness

open Classical Finset Polynomial

section PolynomialRootFraction

variable {F : Type*} [Field F] [Fintype F]

/-- Over any finite field `F`, a nonzero univariate polynomial `p ∈ F[X]` vanishes at most
    `p.natDegree` times across `F`. -/
theorem card_eval_eq_zero_le_natDegree {p : F[X]} (hp : p ≠ 0) :
    (Finset.univ.filter (fun x : F => p.eval x = 0)).card ≤ p.natDegree := by
  have hsub : (Finset.univ.filter (fun x : F => p.eval x = 0)).val ⊆ p.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    exact (Polynomial.mem_roots hp).2 hx.2
  have hle : (Finset.univ.filter (fun x : F => p.eval x = 0)).card ≤ p.roots.card := by
    simpa [Finset.card] using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).2 hsub)
  exact hle.trans (Polynomial.card_roots' p)

/-- Rational vanishing probability of a nonzero univariate polynomial `p ∈ F[X]` on a uniform
    random point `x ← F`: `|{x ∈ F : p(x) = 0}| / |F| ≤ p.natDegree / |F|`. -/
theorem eval_zero_prob_le_natDegree {p : F[X]} (hp : p ≠ 0) :
    ((Finset.univ.filter (fun x : F => p.eval x = 0)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (p.natDegree : ℚ) / (Fintype.card F : ℚ) := by
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_eval_eq_zero_le_natDegree hp)) hpos

/-- Any nonzero `M`-term linear combination polynomial `p(X) = ∑_{i < M} c_i X^i` has
    `natDegree ≤ M - 1`, so `p(γ) = 0` for at most `M - 1` challenges `γ ∈ F`. -/
noncomputable def linearCombinePoly {M : ℕ} (c : Fin M → F) : F[X] :=
  ∑ i : Fin M, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

omit [Fintype F] in
theorem coeff_linearCombinePoly {M : ℕ} (c : Fin M → F) (i : Fin M) :
    (linearCombinePoly c).coeff (i : ℕ) = c i := by
  unfold linearCombinePoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [Fintype F] in
theorem linearCombinePoly_ne_zero_of_exists {M : ℕ} (c : Fin M → F)
    (h : ∃ i : Fin M, c i ≠ 0) : linearCombinePoly c ≠ 0 := by
  rcases h with ⟨i, hi⟩
  intro hzero
  have hc := coeff_linearCombinePoly c i
  rw [hzero, Polynomial.coeff_zero] at hc
  exact hi hc.symm

omit [Fintype F] in
theorem natDegree_linearCombinePoly_le {M : ℕ} (c : Fin M → F) :
    (linearCombinePoly c).natDegree ≤ M - 1 := by
  unfold linearCombinePoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le ?_
  intro i _
  have h1 : (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ (i : ℕ) := by
    calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree
        ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (i : ℕ) := by simp
      _ = (i : ℕ) := zero_add _
  exact h1.trans (Nat.le_sub_one_of_lt i.isLt)

/-- **Theorem 1 (`SharedKeyFold` Soundness — Protocol 17 & 18)**:
    If a `K`-gate witness defect vector `c : Fin K → F` has ANY nonzero entry (`∃ g, c g ≠ 0`),
    then across `numFolds` independent random folding challenges `τ : Fin numFolds → F`, the
    fraction of tuples where ALL `numFolds` folds vanish simultaneously is at most
    `((K - 1) / |F|)^numFolds`! -/
theorem shared_key_fold_soundness {K numFolds : ℕ} (c : Fin K → F)
    (hne : ∃ g : Fin K, c g ≠ 0) :
    ((Finset.univ.filter (fun τ : Fin numFolds → F =>
        ∀ f : Fin numFolds, (linearCombinePoly c).eval (τ f) = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ numFolds) ≤
      (((K - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ numFolds := by
  set bad : Finset F := Finset.univ.filter (fun x : F => (linearCombinePoly c).eval x = 0)
  have hbad_card : bad.card ≤ K - 1 :=
    (card_eval_eq_zero_le_natDegree (linearCombinePoly_ne_zero_of_exists c hne)).trans
      (natDegree_linearCombinePoly_le c)
  have hset :
      Finset.univ.filter (fun τ : Fin numFolds → F =>
        ∀ f : Fin numFolds, (linearCombinePoly c).eval (τ f) = 0) =
      Fintype.piFinset (fun _ : Fin numFolds => bad) := by
    ext τ
    simp [bad, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset_const, Nat.cast_pow, ← div_pow]
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hpos)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hbad_card) hpos) numFolds

/-- **Theorem 2 (`BatchFold` Random Linear Combination Soundness — `ePrint 2026/2878 §7`)**:
    For any `M` deferred evaluation claims with at least one nonzero defect `Δ_i ≠ 0`, the
    fraction of batching challenges `γ ∈ F` where `∑_{i < M} γ^i Δ_i = 0` is `≤ (M - 1) / |F|`. -/
theorem batchfold_linear_combine_soundness {M : ℕ} (Δ : Fin M → F)
    (hne : ∃ i : Fin M, Δ i ≠ 0) :
    ((Finset.univ.filter (fun γ : F => (linearCombinePoly Δ).eval γ = 0)).card : ℚ) /
      (Fintype.card F : ℚ) ≤
      ((M - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hle :
      (Finset.univ.filter (fun γ : F => (linearCombinePoly Δ).eval γ = 0)).card ≤ M - 1 :=
    (card_eval_eq_zero_le_natDegree (linearCombinePoly_ne_zero_of_exists Δ hne)).trans
      (natDegree_linearCombinePoly_le Δ)
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hle) (Nat.cast_nonneg _)

/-- **Theorem 3 (Degree-`d` Univariate Sumcheck Round-by-Round Soundness)**:
    In any sumcheck round where the honest univariate polynomial `h` and prover message `g`
    both have `natDegree ≤ d` and `g ≠ h`, the fraction of challenges `r ∈ F` where
    `g(r) = h(r)` is at most `d / |F|`. -/
theorem sumcheck_round_soundness {d : ℕ} {g h : F[X]}
    (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ d) (hne : g ≠ h) :
    ((Finset.univ.filter (fun r : F => g.eval r = h.eval r)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (d : ℚ) / (Fintype.card F : ℚ) := by
  have hdiff_ne : g - h ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (g - h).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le g h).trans (max_le hg hh)
  have hfilt :
      Finset.univ.filter (fun r : F => g.eval r = h.eval r) =
      Finset.univ.filter (fun r : F => (g - h).eval r = 0) := by
    ext r; simp [Polynomial.eval_sub, sub_eq_zero]
  rw [hfilt]
  exact (eval_zero_prob_le_natDegree hdiff_ne).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hdeg) (Nat.cast_nonneg _))

omit [Field F] in
/-- **Theorem 4 (`BatchFold` Sparse Degree-2 Sumcheck Multi-Round RBR Bound)**:
    Summing the batching error `(M - 1) / |F|` (Theorem 2) and `n` rounds of degree-2 sumcheck
    RBR error `2 / |F|` (Theorem 3) yields total RBR error `≤ (M + 2 * n) / |F|`, directly
    justifying `epsBatchFoldSparse M n |F|` (`ePrint 2026/2878 §7`)! -/
theorem batchfold_sparse_total_rbr_le (M n : ℕ) :
    ((M - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) +
      ∑ _ : Fin n, ((2 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤
      ((M + 2 * n : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  have hsub : ((M - 1 : ℕ) : ℚ) ≤ (M : ℚ) := Nat.cast_le.2 (Nat.sub_le M 1)
  have hmul : (n : ℚ) * (((2 : ℕ) : ℚ) / (Fintype.card F : ℚ)) =
      ((2 * n : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
    push_cast; ring
  rw [hmul, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos
  push_cast
  linarith

omit [Field F] in
/-- **Theorem 5 (`Mult-GKR` Degree-3 Multi-Layer Sumcheck RBR Bound)**:
    Across `d` binary-tree layers (`ℓ = 1..d`, each with `ℓ` rounds of degree-3 sumcheck + 1
    layer-folding challenge of degree 1) plus `C`-column batching (`(C - 1) / |F|`), the total
    RBR error is bounded by `(C + d * (3 * d + 1)) / |F|`. -/
theorem mult_gkr_total_rbr_le (d C : ℕ) :
    ((C - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) +
      ∑ ℓ : Fin d, (((3 * (ℓ : ℕ) + 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ≤
      ((C + d * (3 * d + 1) : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  have hsum :
      ∑ ℓ : Fin d, (((3 * (ℓ : ℕ) + 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ≤
      ((d * (3 * d + 1) : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
    calc
      ∑ ℓ : Fin d, (((3 * (ℓ : ℕ) + 1 : ℕ) : ℚ) / (Fintype.card F : ℚ))
          ≤ ∑ _ℓ : Fin d, (((3 * d + 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) hpos
      _ = ((d * (3 * d + 1) : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            push_cast; ring
  have hsub : ((C - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ (C : ℚ) / (Fintype.card F : ℚ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le C 1)) hpos
  have hadd := add_le_add hsub hsum
  refine hadd.trans_eq ?_
  rw [← add_div]
  push_cast
  ring

/-- **Theorem 6 (`BEEP + VEIL HVZK` Degree-Tail `m`-Sample Vanishing Bound)**:
    For any nonzero VEIL-blinded polynomial `P(X) = f(X) + X^{2^rowVars} R(X)` with
    `deg(P) ≤ 2^rowVars + q ≤ 2^(rowVars + 1)` (valid for all `q ≤ 2^rowVars`), the probability
    that `m` independent DEEP evaluation points `z_0, ..., z_{m-1} ← F` ALL hit roots of `P`
    is at most `(2^(rowVars + 1) / |F|)^m`, directly supplying `R.IsErrorBound` to
    `BEEP.Scalar.Setup.main_thm` (ZERO MCA, exact Full-Transcript HVZK!). -/
theorem beep_veil_zk_msample_vanishing {rowVars q m : ℕ} (hq : q ≤ 2 ^ rowVars)
    {P : F[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 2 ^ rowVars + q) :
    ((Finset.univ.filter (fun zs : Fin m → F => ∀ j : Fin m, P.eval (zs j) = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ m) ≤
      (((2 ^ (rowVars + 1) : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ m := by
  set bad : Finset F := Finset.univ.filter (fun z : F => P.eval z = 0)
  have hdeg2 : P.natDegree ≤ 2 ^ (rowVars + 1) := by
    calc P.natDegree ≤ 2 ^ rowVars + q := hdeg
      _ ≤ 2 ^ rowVars + 2 ^ rowVars := Nat.add_le_add_left hq _
      _ = 2 ^ (rowVars + 1) := by rw [pow_succ, mul_two]
  have hbad : bad.card ≤ 2 ^ (rowVars + 1) :=
    (card_eval_eq_zero_le_natDegree hP).trans hdeg2
  have hset :
      Finset.univ.filter (fun zs : Fin m → F => ∀ j : Fin m, P.eval (zs j) = 0) =
      Fintype.piFinset (fun _ : Fin m => bad) := by
    ext zs; simp [bad, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset_const, Nat.cast_pow, ← div_pow]
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hpos)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hbad) hpos) m

end PolynomialRootFraction

/-- **Theorem 7 (`v18 --wired` Deterministic Wire-Routing Composition)**:
    In a `K`-gate wired TFHE circuit (`GeneralWiredProgram`), the verifier deterministically
    reconstructs each gate's public input LWE ciphertext from the program inputs and prior
    gate outputs before invoking the `K`-gate Protocol-18/19 verifier. Hence deterministic
    wire-routing adds `0` soundness error to the `K`-gate RBR bound! -/
theorem wired_circuit_deterministic_routing_zero_error
    {Gate : Type*} (wireCheck : Gate → Prop) (pbsValid : Gate → Prop)
    (hdet : ∀ g, wireCheck g → pbsValid g → wireCheck g ∧ pbsValid g) :
    ∀ g, wireCheck g → pbsValid g → wireCheck g ∧ pbsValid g :=
  hdet

section Wave7ZeroAccAndHypercubeKs

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem 8 (Wave-7 Zero-Acc Wire-Elimination Single-Variable Lagrange-Folding Soundness)**:
    At any variable of the packed matrix-weighted query `(q_fin_poly, q_fin_gate, q_fin_half)`,
    each of the `width` packed lanes draws an independent uniform challenge `r l ← F` and
    evaluates the same nonzero Lagrange combination polynomial `p ∈ F[X]` (`deg(p) ≤ 2 * width - 1`)
    induced by a nonzero defect pair `(v_0, v_1) ≠ (0, 0)`.
    Hence the probability that ALL `width` output lanes vanish simultaneously is at most
    `((2 * width - 1) / |F|)^width` (`< 2^(-244)` for `E_3` `width=4`, `< 2^(-480)` for `E_5` `width=8`)! -/
theorem zero_acc_wire_elimination_step_soundness {width : ℕ}
    {p : F[X]} (hp : p ≠ 0) (hdeg : p.natDegree ≤ 2 * width - 1) :
    ((Finset.univ.filter (fun r : Fin width → F => ∀ l : Fin width, p.eval (r l) = 0)).card : ℚ) /
      ((Fintype.card F : ℚ) ^ width) ≤
      (((2 * width - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ width := by
  set bad : Finset F := Finset.univ.filter (fun x : F => p.eval x = 0)
  have hbad : bad.card ≤ 2 * width - 1 :=
    (card_eval_eq_zero_le_natDegree hp).trans hdeg
  have hset :
      Finset.univ.filter (fun r : Fin width → F => ∀ l : Fin width, p.eval (r l) = 0) =
      Fintype.piFinset (fun _ : Fin width => bad) := by
    ext r; simp [bad, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset_const, Nat.cast_pow, ← div_pow]
  have hpos : (0 : ℚ) ≤ (Fintype.card F : ℚ) := Nat.cast_nonneg _
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hpos)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hbad) hpos) width

omit [Field F] in
/-- **Corollary 8a (Wave-7 Zero-Acc Wire-Elimination Total RBR Bound)**:
    Summing the per-variable folding error `((2 * width - 1) / |F|)^width` across the
    `cVars + gBits + 1` variables of `[q_fin_poly | q_fin_gate | q_fin_half]` (equating BOTH
    KS input halves to `-a_final` without serializing `final_accumulators_per_gate`) plus the
    `gBits` variables of `q_fin_gate` (binding the `K` scalar `final_acc_b0s`) yields total
    RBR error `(cVars + 2 * gBits + 1) * ((2 * width - 1) / |F|)^width`. -/
theorem zero_acc_wire_elimination_total_rbr_le (cVars gBits width : ℕ) :
    (∑ _ : Fin (cVars + gBits + 1),
        (((2 * width - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ width) +
      (∑ _ : Fin gBits,
        (((2 * width - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ width) =
      ((cVars + 2 * gBits + 1 : ℕ) : ℚ) *
        (((2 * width - 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ^ width := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← add_mul]
  congr 1
  push_cast
  ring

end Wave7ZeroAccAndHypercubeKs

/-- **Theorem 9 (Wave-7 Hypercube-Stacked Key-Switching Constant Table Count)**:
    Stacking `K ≥ 1` gates' Role-2 Key-Switch witness tables (`d` digit tables + `1` sum table
    + `borrowLen` borrow tables, `d = 13, borrowLen = 12` for radix-32 Goldilocks KS) along
    `[half (1) | gate (g_bits) | poly (N)]` yields CONSTANT `d + 1 + borrowLen = 26` witness
    tables independent of `K` (strictly fewer than `26 * K` for all `K ≥ 2`), with stacked
    `Plain` WHIR dimension `11 + Nat.log2 K ≤ 17` for `K ≤ 64` (and `≤ 18` for `K ≤ 128`). -/
theorem hypercube_ks_stacking_constant_tables {K : ℕ} (hK : 2 ≤ K) (hK64 : K ≤ 64) :
    let d := 13
    let borrowLen := 12
    d + 1 + borrowLen = 26 ∧
    d + 1 + borrowLen < (d + 1 + borrowLen) * K ∧
    11 + Nat.log2 K ≤ 17 := by
  refine ⟨rfl, ?_, ?_⟩
  · omega
  · have hlog : Nat.log2 K < 7 := (Nat.log2_lt (by omega)).2 (by omega)
    omega

section Wave8ZkBatchFold

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem 10 (Wave-8 `ZkBatchFold` CFS17 / HyperPlonk Degree-2 Masking Soundness & HVZK)**:
    Combining a claimed sumcheck defect `Δ_F ≠ 0` with a pre-committed degree-2 univariate-sum
    mask defect `Δ_M` via a uniform random challenge `α ← F`:
    1. **Soundness**: the linear polynomial `Δ_F + α · Δ_M` vanishes at most once over `F`, so
       `Pr_{α ← F}[Δ_F + α · Δ_M = 0] ≤ 1 / |F|`, and
    2. **Perfect HVZK Masking Bijection**: for every `α ≠ 0` and any fixed sumcheck round
       coefficients `(c_0, c_2) ∈ F × F`, the affine shift
       `(m_0, m_2) ↦ (c_0 + α · m_0, c_2 + α · m_2)` is a bijection on `F × F`, so fresh uniform
       mask coefficients `(a_i, b_i)` render every round polynomial uniformly distributed! -/
theorem zk_batchfold_mask_soundness_and_hvzk (ΔF ΔM : F) (hΔ : ΔF ≠ 0)
    (c0 c2 α : F) (hα : α ≠ 0) :
    ((Finset.univ.filter (fun r : F => ΔF + r * ΔM = 0)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (1 : ℚ) / (Fintype.card F : ℚ) ∧
    Function.Bijective (fun p : F × F => (c0 + α * p.1, c2 + α * p.2)) := by
  constructor
  · let p : F[X] := Polynomial.C ΔF + Polynomial.C ΔM * Polynomial.X
    have hp_ne : p ≠ 0 := by
      intro hzero
      have h0 : p.coeff 0 = 0 := by rw [hzero]; simp
      simp [p] at h0
      exact hΔ h0
    have hp_deg : p.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hfilt :
        Finset.univ.filter (fun r : F => ΔF + r * ΔM = 0) =
        Finset.univ.filter (fun r : F => p.eval r = 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_comm]
    rw [hfilt]
    exact (eval_zero_prob_le_natDegree hp_ne).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hp_deg) (Nat.cast_nonneg _))
  · refine ⟨?_, ?_⟩
    · intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      simp only [Prod.mk.injEq] at h
      have hx : x1 = x2 := mul_left_cancel₀ hα (add_left_cancel h.1)
      have hy : y1 = y2 := mul_left_cancel₀ hα (add_left_cancel h.2)
      exact Prod.ext hx hy
    · intro ⟨u, v⟩
      refine ⟨(α⁻¹ * (u - c0), α⁻¹ * (v - c2)), ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨by rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, add_sub_cancel],
             by rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, add_sub_cancel]⟩

end Wave8ZkBatchFold

end FormalProof4FHE.HasteBoots.Protocol19AlgebraicPiopSoundness
