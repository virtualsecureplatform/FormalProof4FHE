module

public import FormalProof4FHE.HasteBoots.BlockCode
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Coordinate polynomial encoding

The input is coefficient-block-major, coordinate-minor, as in the Rust row
encoder. This is direct polynomial evaluation; equality with the bit-reversed
negacyclic NTT implementation remains a separate refinement obligation.
-/

open scoped BigOperators
open Polynomial

namespace FormalProof4FHE.HasteBoots.BlockEncoder

variable {F Position : Type*} [Field F] {m b : ℕ}

/-- The polynomial for one symbol coordinate. -/
noncomputable def polynomial (input : Fin m → Fin b → F) (lane : Fin b) : F[X] :=
  ∑ j : Fin m, C (input j lane) * X ^ (j : ℕ)

/-- Direct encoder with the same coordinate layout as `encode_row`. -/
def encode (domain : Position → F) (input : Fin m → Fin b → F) :
    Position → Fin b → F :=
  fun pos lane => ∑ j : Fin m, input j lane * domain pos ^ (j : ℕ)

theorem degree_polynomial_lt (input : Fin m → Fin b → F) (lane : Fin b) :
    (polynomial input lane).degree < m :=
  Polynomial.degree_sum_fin_lt _

theorem encode_eq_eval (domain : Position → F) (input : Fin m → Fin b → F)
    (pos : Position) (lane : Fin b) :
    encode domain input pos lane = (polynomial input lane).eval (domain pos) := by
  simp [encode, polynomial, Polynomial.eval_finsetSum]

theorem coeff_polynomial (input : Fin m → Fin b → F) (lane : Fin b) (j : Fin m) :
    (polynomial input lane).coeff (j : ℕ) = input j lane := by
  classical
  simp [polynomial, Polynomial.finsetSum_coeff, Fin.val_inj]

/-- Distinct coefficient tables cannot have the same word on a sufficiently large domain. -/
theorem encode_injective [Fintype Position] (domain : Position ↪ F)
    (enough : m ≤ Fintype.card Position) :
    Function.Injective (encode domain : (Fin m → Fin b → F) → Position → Fin b → F) := by
  intro input other heq
  funext j lane
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have bound (t : Fin m → Fin b → F) : (polynomial t lane).natDegree < m := by
    by_cases h : polynomial t lane = 0
    · simpa [h] using hm
    · exact (Polynomial.natDegree_lt_iff_degree_lt h).2 (degree_polynomial_lt t lane)
  have hp : polynomial input lane = polynomial other lane :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ domain.injective
      (fun pos => by
        rw [← encode_eq_eval, ← encode_eq_eval]
        exact congrFun (congrFun heq pos) lane)
      ((max_lt_iff.mpr ⟨bound input, bound other⟩).trans_le enough)
  have hc := congrArg (fun p : F[X] => p.coeff (j : ℕ)) hp
  simpa only [coeff_polynomial] using hc

/-- Exactly `m` specified whole columns in an injective evaluation domain
determine a unique coefficient table. The encoder can extend arbitrary
values on those columns. -/
theorem existsUnique_encode_on_columns (domain : Position ↪ F) (known : Finset Position)
    (raw : Position → Fin b → F) (count : known.card = m) :
    ∃! input : Fin m → Fin b → F, ∀ position ∈ known, encode domain input position = raw position := by
  classical
  let interpolant (lane : Fin b) := Lagrange.interpolate known domain (fun position => raw position lane)
  let input (j : Fin m) (lane : Fin b) := (interpolant lane).coeff j.val
  have agreed : ∀ position ∈ known, encode domain input position = raw position := by
    intro position member
    funext lane
    have atNode : (interpolant lane).eval (domain position) = raw position lane :=
      Lagrange.eval_interpolate_at_node _ domain.injective.injOn member
    have degree : (interpolant lane).degree < m := by
      rw [← count]
      exact Lagrange.degree_interpolate_lt _ domain.injective.injOn
    have natDegree : (interpolant lane).natDegree < m := by
      by_cases zero : interpolant lane = 0
      · simpa only [zero, natDegree_zero, ← count] using
          Finset.card_pos.mpr ⟨position, member⟩
      · exact (Polynomial.natDegree_lt_iff_degree_lt zero).mpr degree
    rw [encode, ← atNode, Polynomial.eval_eq_sum_range' natDegree]
    exact Fin.sum_univ_eq_sum_range (fun j => (interpolant lane).coeff j * domain position ^ j) m
  refine ⟨input, agreed, fun other otherAgreed => ?_⟩
  let restricted : {position // position ∈ known} ↪ F :=
    (Function.Embedding.subtype fun position => position ∈ known).trans domain
  have enough : m ≤ Fintype.card {position // position ∈ known} := by
    rw [Fintype.card_coe, count]
  apply encode_injective restricted enough
  funext position
  exact (otherAgreed position.val position.property).trans (agreed position.val position.property).symm

/-- The semantic row encoder lands in precisely the code whose distance was proved. -/
theorem encode_mem_code [Fintype Position] [NeZero b]
    (domain : Position ↪ F) (input : Fin m → Fin b → F) :
    encode domain input ∈ BlockCode.code domain m b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  change ∀ lane : Fin b, (fun pos => encode domain input pos lane) ∈
    ReedSolomon.code domain ((b * m) / b)
  rw [Nat.mul_div_right _ hb]
  intro lane
  exact ReedSolomon.mem_code_of_polynomial_of_degree_lt_of_eval
    (polynomial input lane) (degree_polynomial_lt input lane)
    (fun pos => encode_eq_eval domain input pos lane)

/-- Encoding is base-linear, including the actual order of the symbol coordinates. -/
theorem encode_add (domain : Position → F) (input other : Fin m → Fin b → F) :
    encode domain (input + other) = encode domain input + encode domain other := by
  classical
  ext pos lane
  simp [encode, add_mul, Finset.sum_add_distrib]

theorem encode_smul (domain : Position → F) (a : F) (input : Fin m → Fin b → F) :
    encode domain (a • input) = a • encode domain input := by
  classical
  ext pos lane
  simp [encode, mul_assoc, Finset.mul_sum]

end FormalProof4FHE.HasteBoots.BlockEncoder
