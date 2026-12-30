module
public import FormalProof4FHE.HasteBoots.HayateGoldConvolution

@[expose] public section
/-! Single sextic multiplication in the order used by goldilocks_ext6_mul.
Products are widened before each multiply. The wrapped diagonal is
scaled before the low-degree products are added. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

open HayateSwitch.Wire (Sextic value)

def term (a b : Sextic) (i : IJ) := prod a b i % 2^128

def addTerms (a b : Sextic) (u : Acc) (l : List IJ) : Acc :=
  l.foldl (fun x i => plus x (term a b i)) u

def start (a b : Sextic) : List IJ → Acc
  | [] => (0,0)
  | i::is => addTerms a b (term a b i,0) is

def lane (a b : Sextic) (k : Fin 6) : Acc :=
  match wrapped k with
  | [] => start a b (direct k)
  | i::is => addTerms a b (seven (start a b (i::is))) (direct k)

def multiply (a b : Sextic) : Sextic := fun k => finish (lane a b k)

variable (a b : Sextic)

theorem term_eq (i : IJ) : term a b i = prod a b i :=
  Nat.mod_eq_of_lt (prod_lt _ _)

theorem coeff_bound (l : List IJ) : coeff a b l ≤ l.length * 2^128 := by
  induction l with
  | nil => simp [coeff]
  | cons i l ih =>
    change prod a b i + coeff a b l ≤ (l.length+1) * 2^128
    have h : prod a b i < 2^128 := prod_lt _ _
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add ih h.le

theorem terms_ok {u : Acc} {n : ℕ} (l : List IJ) (h : Holds u n)
    (size : n + coeff a b l < 2^192) :
    Holds (addTerms a b u l) (n + coeff a b l) := by
  induction l generalizing n u with
  | nil => simpa [coeff,addTerms] using h
  | cons i l ih =>
    change n + (prod a b i + coeff a b l) < 2^192 at size
    change Holds (addTerms a b (plus u (term a b i)) l) (n + (prod a b i + coeff a b l))
    rw [term_eq,← Nat.add_assoc]
    exact ih (h.plus (prod_lt _ _) (by omega)) (by omega)

theorem start_ok (l : List IJ) (size : coeff a b l < 2^192) :
    Holds (start a b l) (coeff a b l) := by
  cases l with
  | nil => exact zero
  | cons i l =>
    rw [start,term_eq]
    exact terms_ok _ _ _ (init (prod a b i) (prod_lt _ _)) size

theorem convolution_bound (k : Fin 6) : convolution a b k ≤ 36 * 2^128 := by
  have d := coeff_bound a b (direct k)
  have w := coeff_bound a b (wrapped k)
  rw [(direct_eq k).2.1] at d
  rw [(wrapped_eq k).2.1] at w
  unfold convolution
  norm_num only [Nat.reducePow] at *
  omega

theorem lane_ok (k : Fin 6) : Holds (lane a b k) (convolution a b k) := by
  have h := convolution_bound a b k
  unfold convolution at *
  unfold lane
  split
  next eq =>
    rw [eq] at h ⊢
    change coeff a b (direct k) + 0*7 ≤ _ at h
    change Holds _ (coeff a b (direct k) + 0*7)
    exact start_ok _ _ _ (by omega)
  next i is eq =>
    rw [eq] at h ⊢
    rw [Nat.add_comm]
    refine terms_ok _ _ _ ((start_ok _ _ _ ?_).seven ?_) ?_ <;> omega

theorem multiply_value : value (multiply a b) = value a * value b := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply]
  funext k
  have h := convolution_bound a b k
  exact ((lane_ok a b k).finish (by omega)).trans (convolution_eq a b k)


end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy
