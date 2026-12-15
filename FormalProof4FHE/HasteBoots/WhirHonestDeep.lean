module
public import FormalProof4FHE.HasteBoots.WhirHonestHistograms

@[expose] public section
/-! The two-point tail condition in the public measurement relation.
Interpolation here only constructs a witness for the relation. It gives
no commitment or prior choice of the tail polynomial. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDeep
open WhirGoldFour (K)
open WhirJointSource (Values up)
open WhirJointList (Bundle encoded)
open WhirCosetEvaluation (value)
open Polynomial
noncomputable section

variable (d : ℕ) (v : ℕ → K) (x y : Fin 2 → K)

def Compatible :=
  (∀ i, x i = 0 → y i = value d v 0) ∧
  (x 0 = x 1 → y 0 = y 1)

def residual (i : Fin 2) := (y i - value d v (x i)) / (x i)^(2^d)

def line : K[X] :=
  C (residual d v x y 0) + (X - C (x 0)) *
    C ((residual d v x y 1 - residual d v x y 0) / (x 1 - x 0))

theorem at_point (h : Compatible d v x y) (i : Fin 2) :
    (line d v x y).eval (x i) = residual d v x y i := by
  fin_cases i
  · simp [line]
  · change (line d v x y).eval (x 1) = residual d v x y 1
    by_cases e : x 0 = x 1
    · simp [line,residual,e,h.2 e]
    · simp only [line,eval_add,eval_C,eval_mul,eval_sub,eval_X]
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm e)),add_sub_cancel]

theorem interpolate (h : Compatible d v x y) (i : Fin 2) :
    value d v (x i) + (x i)^(2^d) * (line d v x y).eval (x i) = y i := by
  rw [at_point d v x y h,residual]
  by_cases e : x i = 0
  · simp [h.1 i e,e]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ e),add_sub_cancel]

theorem criterion :
    (∃ z : K[X], ∀ i, value d v (x i) + (x i)^(2^d) * z.eval (x i) = y i) ↔
      Compatible d v x y := by
  constructor
  · rintro ⟨z,h⟩
    constructor
    · intro i e
      rw [← h i,e,zero_pow (by positivity : 2^d ≠ 0),zero_mul,add_zero]
    · intro e
      rw [← h 0,← h 1,e]
  · exact fun h => ⟨line d v x y,interpolate d v x y h⟩

variable {r : ℕ} (rows : Values r) (tails : Bundle r)

def deep (i : Fin r) (l : Fin 2) := (encoded d (up rows) tails i).eval (x l)

theorem computed (i : Fin r) (l : Fin 2) :
    value d (up rows i) (x l) + (x l)^(2^d) * (tails i).eval (x l) =
      deep d x rows tails i l := by
  rw [deep,encoded,WhirMaskedTail.value,← WhirOodBinding.value_eq
    (WhirOodBinding.degree d (up rows i)) (WhirOodBinding.represents_poly d (up rows i))]

end
end FormalProof4FHE.HasteBoots.WhirHonestDeep
