module

public import FormalProof4FHE.HasteBoots.JointMatrixOpening

@[expose] public section

/-!
# Explicit PCS arithmetic parameters

For positive message and symbol widths, both scalar lifted RS and base block
RS have minimum distance L-m+1 (with truncating Nat subtraction). Expanding
the exact shared-column miss terms removes the auxiliary field and domain
from the arithmetic loss. The ordered query quota remains a public protocol
parameter; it is not a bound on adversary oracle work.
-/

namespace FormalProof4FHE.HasteBoots.PCSParameters

noncomputable section

def distance (height m : ℕ) : ℕ := 2 ^ height - m + 1

def miss (height queries delta : ℕ) : ENNReal :=
  (((2 ^ height - delta : ℕ) : ENNReal) / (2 ^ height : ℕ)) ^ queries

def error (q b height m queries radius : ℕ) : ENNReal :=
  (distance height m : ENNReal) / (q : ENNReal) ^ b +
    max (miss height queries (distance height m - radius)) (miss height queries (radius + 1))

/-- Exact disagreement threshold for one earlier native opening to supply the
68-bit history budget used by radius-eight extraction. -/
theorem extraction_history_miss_iff (delta : ℕ) :
    miss 5 128 delta ≤ ((2 : ENNReal)^68)⁻¹ ↔ 10 ≤ delta := by
  have mono {a b : ℕ} (h : a ≤ b) : miss 5 128 b ≤ miss 5 128 a := by
    unfold miss
    apply pow_le_pow_left'
    apply ENNReal.div_le_div_right
    exact_mod_cast Nat.sub_le_sub_left h (2^5)
  have ten : miss 5 128 10 ≤ ((2 : ENNReal)^68)⁻¹ := by
    change ((22 : ENNReal)/32)^128 ≤ _
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
  have nine : ((2 : ENNReal)^68)⁻¹ < miss 5 128 9 := by
    change _ < ((23 : ENNReal)/32)^128
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
  constructor
  · intro small
    by_contra! h
    exact (not_lt_of_ge small) (nine.trans_le (mono (by omega)))
  · intro h
    exact (mono h).trans ten

/-- For the native 32-column extraction source, optimizing the radius alone
still leaves at least 19 of 32 columns in one of the two miss estimates. -/
theorem extraction_miss_floor (queries radius : ℕ) :
    ((19 : ENNReal) / 32)^queries ≤
      max (miss 5 queries (distance 5 8 - radius)) (miss 5 queries (radius+1)) := by
  have estimate (delta : ℕ) (small : delta ≤ 13) :
      ((19 : ENNReal) / 32)^queries ≤ miss 5 queries delta := by
    apply pow_le_pow_left'
    change (19 : ENNReal) / 32 ≤ ((32-delta : ℕ) : ENNReal) / 32
    apply ENNReal.div_le_div_right
    exact_mod_cast (show 19 ≤ 32-delta by omega)
  by_cases low : radius ≤ 12
  · exact (estimate _ (by omega)).trans (le_max_right _ _)
  · exact (estimate _ (by unfold distance; norm_num; omega)).trans (le_max_left _ _)

/-- The relaxed minimum is attained at radius twelve. -/
theorem extraction_miss_floor_attained (queries : ℕ) :
    max (miss 5 queries (distance 5 8 - 12)) (miss 5 queries (12+1)) =
      ((19 : ENNReal)/32)^queries := by
  norm_num [miss, distance]

/-- The native query count cannot reach the target using the two-case PCS
estimate, even if its radius constraint is relaxed. -/
theorem extraction_native128_error_above_target (q b radius : ℕ) :
    ((2 : ENNReal)^97)⁻¹ < error q b 5 8 128 radius := by
  have strict : ((2 : ENNReal)^97)⁻¹ < ((19 : ENNReal)/32)^128 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  exact (strict.trans_le (extraction_miss_floor 128 radius)).trans_le (le_add_left le_rfl)

/-- The same expression in finite nonnegative reals, for arithmetic checking. -/
def finiteError (q b height m queries radius : ℕ) : NNReal :=
  (distance height m : NNReal) / (q : NNReal) ^ b +
    max ((((2 ^ height - (distance height m - radius) : ℕ) : NNReal) / (2 ^ height : ℕ)) ^ queries)
      ((((2 ^ height - (radius + 1) : ℕ) : NNReal) / (2 ^ height : ℕ)) ^ queries)

/-- Nonzero alphabet size is essential: ENNReal division by zero cannot be
identified with finite-real division. No loss term is discarded in this bridge. -/
theorem finiteError_coe (q b height m queries radius : ℕ) (nonzero : q ≠ 0) :
    (finiteError q b height m queries radius : ENNReal) = error q b height m queries radius := by
  have alphabetNonzero : (q : NNReal) ^ b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr nonzero)
  have lengthNonzero : ((2 ^ height : ℕ) : NNReal) ≠ 0 := by positivity
  simp only [finiteError, error, miss, ENNReal.coe_add, ENNReal.coe_max, ENNReal.coe_pow,
    ENNReal.coe_div alphabetNonzero, ENNReal.coe_div lengthNonzero, ENNReal.coe_natCast]

theorem error_ne_top (q b height m queries radius : ℕ) (nonzero : q ≠ 0) :
    error q b height m queries radius ≠ ⊤ := by
  rw [← finiteError_coe q b height m queries radius nonzero]
  exact ENNReal.coe_ne_top

variable {F K : Type} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
  [Algebra F K] [Fintype F] [Fintype K] {height m b : ℕ} [NeZero m] [NeZero b]

omit [DecidableEq F] [Fintype F] [Fintype K] in
/-- Scalar distance is independent of which degree-b extension is constructed. -/
theorem lifted_distance (domain : Fin (2 ^ height) ↪ F) :
    Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) m :
      Set (Fin (2 ^ height) → K)) = distance height m := by
  rw [ReedSolomon.minDist_eq_card_sub_min_add_1]
  simp only [Fintype.card_fin, distance]
  omega

omit [Fintype F] in
theorem block_distance (domain : Fin (2 ^ height) ↪ F) :
    Code.minDist (BlockCode.code domain m b : Set (Fin (2 ^ height) → Fin b → F)) = distance height m := by
  simpa only [Fintype.card_fin, distance] using BlockCode.minDist domain m b (Nat.pos_of_ne_zero (NeZero.ne m))

theorem miss_eq (queries delta : ℕ) :
    ColumnOpening.missBound (Fin (2 ^ height)) queries delta = miss height queries delta := by
  simp only [ColumnOpening.missBound, miss, Fintype.card_fin]

omit [Fintype K] in
/-- Exact equality, retaining both competing miss terms and the AHIV22 loss. -/
theorem error_eq (domain : Fin (2 ^ height) ↪ F) (queries radius : ℕ) :
    JointMatrixOpening.error (K := K) (m := m) (b := b) (queries := queries) domain radius =
      error (Fintype.card F) b height m queries radius := by
  simp only [JointMatrixOpening.error, lifted_distance, block_distance, miss_eq, error]

end

end FormalProof4FHE.HasteBoots.PCSParameters
