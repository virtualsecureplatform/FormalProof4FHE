module
public import FormalProof4FHE.HasteBoots.WhirBooleanRows
public import FormalProof4FHE.HasteBoots.WhirCandidateLedger

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMaskedTail
open WhirBooleanRows WhirAgreement Polynomial Finset
noncomputable section

variable {F : Type} [Field F] {d n q : ℕ}

/-- Coefficients appended above the Boolean row. -/
def restore (d : ℕ) (p tail : F[X]) := p + X^(2^d) * tail

theorem degree (p tail : F[X]) (hp : p.natDegree < 2^d)
    (ht : tail.natDegree < q ∨ tail = 0) :
    (restore d p tail).natDegree < 2^d + q := by
  rcases ht with h|rfl
  · apply (natDegree_add_le _ _).trans_lt
    apply max_lt (by omega)
    apply (natDegree_mul_le).trans_lt
    rw [natDegree_X_pow]
    omega
  · simp only [restore,mul_zero,add_zero]
    omega

theorem value (d : ℕ) (p tail : F[X]) (z : F) :
    (restore d p tail).eval z = p.eval z + z^(2^d) * tail.eval z := by
  simp [restore]

theorem low (d : ℕ) (p tail : F[X]) (i : ℕ) (hi : i < 2^d) :
    (restore d p tail).coeff i = p.coeff i := by
  rw [restore,coeff_add,coeff_X_pow_mul',ite_eq_right (by omega),add_zero]

theorem same_weight (d : ℕ) (p tail : F[X]) (w : ℕ → F) :
    weight d w (restore d p tail) = weight d w p := by
  change dot d _ _ = dot d _ _
  apply sum_congr rfl
  intro i hi
  rw [decode_congr d (low d p tail) i (mem_range.mp hi)]

open scoped Classical in
theorem positions (d : ℕ) (p tail : F[X]) (xs y : Fin n → F) :
    matchesAt xs (fun i => y i - xs i ^ (2^d) * tail.eval (xs i)) p =
      matchesAt xs y (restore d p tail) := by
  ext i
  simp only [matchesAt,mem_filter,value,eq_sub_iff_add_eq]

theorem double_batch (p : F[X]) (hp : p.natDegree < 2^d) (w : ℕ → F)
    (x y g h : F) :
    dot d (decode d p.coeff) (fun i => w i + (g * table x d i + h * table y d i)) =
      weight d w p + g * p.eval x + h * p.eval y := by
  rw [← deep_eval p hp,← deep_eval p hp]
  change _ = dot d (decode d p.coeff) w + _ + _
  unfold dot
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

/-- Exactly the two subtractions made before the first sumcheck.
The public weighted claim is already adjusted for any authenticated OTP. -/
theorem sigma (p tail : F[X]) (hp : p.natDegree < 2^d) (w : ℕ → F)
    (x y g h a b c : F) :
    dot d (decode d p.coeff) (fun i => w i + (g * table x d i + h * table y d i)) =
      a + g * (b - x^(2^d) * tail.eval x) + h * (c - y^(2^d) * tail.eval y) ↔
    weight d w (restore d p tail) - a + g * ((restore d p tail).eval x - b) +
      h * ((restore d p tail).eval y - c) = 0 := by
  rw [double_batch p hp,same_weight,value,value,← sub_eq_zero]
  constructor <;> intro e <;> linear_combination e

end
end FormalProof4FHE.HasteBoots.WhirMaskedTail
