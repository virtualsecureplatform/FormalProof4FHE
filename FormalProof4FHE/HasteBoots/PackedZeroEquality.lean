module

public import FormalProof4FHE.HasteBoots.PackedZeroMixing
public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.Data.MvPolynomial.Degrees
public import ArkLib.ToMathlib.MvPolynomial.SchwartzZippel

@[expose] public section

/-!
# Independent equality-point detection for packed ZeroCheck

For any fixed nonzero Boolean constraint slice, the equality-weighted sum is
its nonzero multilinear extension of total degree at most n. All k independent
equality points miss that slice with probability at most (n/card(F))^k. The
first-message family is still allowed to depend on these points afterwards.
The native flat-table adapter is supplied by `PackedEqualityCube` and
`NativeEqualityTable`; production transcript/Rust refinement remains open.
-/

open scoped BigOperators

namespace FormalProof4FHE.HasteBoots.PackedZeroEquality

noncomputable section

variable {F : Type} [Field F] {n k : ℕ}

abbrev Cell (n : ℕ) := Fin n → Fin 2

/-- Equality-table weight for one Boolean suffix cell. -/
def equality (point : Fin n → F) (cell : Cell n) : F :=
  MvPolynomial.eqTilde (fun index => (cell index : F)) point

/-- The literal multiplicative weights used to construct the native EQ table. -/
theorem equality_prod (point : Fin n → F) (cell : Cell n) :
    equality point cell = ∏ index, if cell index = 0 then 1 - point index else point index := by
  simp only [equality, MvPolynomial.eqTilde, MvPolynomial.eqPolynomial_zeroOne, MvPolynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro index _
  by_cases zero : cell index = 0 <;> simp [zero]

/-- The equality-weighted table sum is precisely its multilinear extension. -/
theorem weighted_sum (point : Fin n → F) (values : Cell n → F) :
    (∑ cell, equality point cell * values cell) = MvPolynomial.eval point (MvPolynomial.MLE values) :=
  (MvPolynomial.MLE_eval point values).symm

theorem mle_degree (values : Cell n → F) : (MvPolynomial.MLE values).totalDegree ≤ n := by
  simpa only [Fintype.card_fin] using
    MvPolynomial.totalDegree_le_card_of_degreeOf_le_one (MvPolynomial.MLE values)
      (MvPolynomial.MLE_degreeOf values)

/-- One independent equality point detects a fixed nonzero constraint slice
except with the ordinary multilinear degree-over-field-size probability. -/
theorem point_bound [Fintype F] [SampleableType F] [SampleableType (Fin n → F)]
    (values : Cell n → F) (nonzero : ∃ cell, values cell ≠ 0) :
    Pr{let point ← $ᵗ (Fin n → F)}[(∑ cell, equality point cell * values cell) = 0] ≤
      (n : ENNReal) / Fintype.card F := by
  classical
  have polynomialNonzero : MvPolynomial.MLE values ≠ 0 := by
    intro equal
    obtain ⟨cell, nonzero⟩ := nonzero
    exact nonzero ((MvPolynomial.MLE_eq_zero_iff values).mp equal cell)
  rw [SampleableType.prEvent_uniformSample]
  cases n with
  | zero =>
      obtain ⟨cell, hcell⟩ := nonzero
      have hempty : (Finset.univ.filter fun point : Fin 0 → F =>
          (∑ c : Cell 0, equality point c * values c) = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro point _
        have hsum : (∑ c : Cell 0, equality point c * values c) = values cell := by
          rw [Finset.sum_eq_single cell
            (fun c _ hne => absurd (funext fun i => Fin.elim0 i) hne)
            (fun h => absurd (Finset.mem_univ cell) h)]
          rw [equality_prod]
          simp
        rw [hsum]
        exact hcell
      rw [hempty]
      simp
  | succ m =>
      have hcount := MvPolynomial.card_filter_eval_eq_zero_le polynomialNonzero (Finset.univ : Finset F)
      have hdeg := mle_degree values
      have hnat : (Finset.univ.filter fun point : Fin (m + 1) → F =>
          (∑ cell, equality point cell * values cell) = 0).card ≤
          (m + 1) * Fintype.card F ^ m := by
        simpa only [weighted_sum, Fintype.piFinset_univ, Finset.card_univ] using
          hcount.trans (Nat.mul_le_mul_right _ hdeg)
      have hcard_ne : (Fintype.card F : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcard_top : (Fintype.card F : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hpow_ne : ((Fintype.card F : ENNReal) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hcard_ne
      have hpow_top : ((Fintype.card F : ENNReal) ^ (m + 1)) ≠ ⊤ := ENNReal.pow_ne_top hcard_top
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.div_le_iff hpow_ne hpow_top]
      calc
        ((Finset.univ.filter fun point : Fin (m + 1) → F =>
            (∑ cell, equality point cell * values cell) = 0).card : ENNReal)
          ≤ (((m + 1) * Fintype.card F ^ m : ℕ) : ENNReal) := Nat.cast_le.mpr hnat
        _ = ((m + 1 : ℕ) : ENNReal) / Fintype.card F * (Fintype.card F : ENNReal) ^ (m + 1) := by
          rw [Nat.cast_mul, Nat.cast_pow, pow_succ, mul_comm ((Fintype.card F : ENNReal) ^ m),
            ← mul_assoc, ENNReal.div_mul_cancel hcard_ne hcard_top]

/-- Repeated equality points remain k independent draws; no distinctness of
the sampled points is required. -/
theorem points_bound [Fintype F] [DecidableEq F] [SampleableType F]
    [SampleableType (Fin n → F)] [SampleableType (Fin k → (Fin n → F))]
    (values : Cell n → F) (nonzero : ∃ cell, values cell ≠ 0) :
    Pr{let points ← $ᵗ (Fin k → (Fin n → F))}[
      ∀ lane, (∑ cell, equality (points lane) cell * values cell) = 0] ≤
      (((n : ENNReal) / Fintype.card F) ^ k) := by
  rw [PackedZeroMixing.all_rows_probability (k := k)
    (fun point : Fin n → F => (∑ cell, equality point cell * values cell) = 0)]
  exact pow_le_pow_left₀ zero_le (point_bound values nonzero) k

/-- A false relation has a fixed Boolean/lane slice. If every honest first
polynomial satisfies the boundary check, all equality points missed that slice. -/
theorem boundary_miss_bound [Fintype F] [DecidableEq F] [SampleableType F]
    [SampleableType (Fin n → F)] [SampleableType (Fin k → (Fin n → F))]
    {Factor Term : Type} [Fintype Term]
    (nodes : PackedSumcheckRound.Node k ↪ F) (arity : Term → ℕ)
    (coefficient : Term → F) (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : Factor → Bool → Cell n → Fin k → F)
    (falseRelation : ¬PackedZeroFirst.Vanishes arity coefficient indices tables) :
    Pr{let points ← $ᵗ (Fin k → (Fin n → F))}[
      PackedZeroFirst.Boundary nodes (PackedZeroFirst.polynomial nodes arity coefficient indices tables
        (fun lane => equality (points lane)))] ≤ (((n : ENNReal) / Fintype.card F) ^ k) := by
  classical
  change ¬∀ bit suffix lane, _ = 0 at falseRelation
  push Not at falseRelation
  obtain ⟨bit, suffix, lane, nonzero⟩ := falseRelation
  apply le_trans (prEvent_mono _ _ _ ?_)
    (points_bound (fun cell => PackedSumcheckRound.expression arity coefficient indices
      (fun factor => tables factor bit cell lane)) ⟨suffix, nonzero⟩)
  intro points checked point
  simpa only [PackedZeroFirst.polynomial_node] using checked point bit lane

end

end FormalProof4FHE.HasteBoots.PackedZeroEquality
