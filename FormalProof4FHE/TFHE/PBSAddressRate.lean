module
public import FormalProof4FHE.TFHE.PBSAddressBias
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
def base (d : ℕ) : ℝ :=
  (addressProxy stock:ℝ)*2560^2/2 - 2560*level d +
    316*5/256 + (788/3)*5/64 + 630*charge

def left (x : BinaryKey) := 5/128 * lowDeviation x
def right (y : TernaryKey) := 5/64 * suffixDeviation y
def price (d : ℕ) (k : Secret) :=
  Real.exp (base d) * ((1 + Real.exp (left k.1)) * Real.exp (right k.2))

theorem price_nonneg (d : ℕ) (k : Secret) : 0 ≤ price d k := by unfold price; positivity

/-- The mean at a tie cancels the prefix-weight term for one sign
and doubles its deviation for the other. -/
theorem price_eq (d : ℕ) (k : Secret) :
    factor k d * (Real.exp (630*charge + bias k.1) + Real.exp (630*charge - bias k.1)) =
      price d k := by
  rw [factor,price,add_mul,one_mul,mul_add,mul_add]
  simp only [← Real.exp_add,cutoff,bias,radius,base,left,right,lowDeviation,suffixDeviation]
  congr 2 <;> ring

def testLaw (rows : RowLaws stock) := (uniform LowFields).prod (rowDist rows)

instance testProb (rows : RowLaws stock) : IsProbabilityMeasure (testLaw rows) := by
  unfold testLaw; infer_instance

variable (rows : RowLaws stock) (t : Twiddles) (k : Secret) (R : RingTape) (ct : Cipher)
    (W : SwitchMasks) (d : ℕ)
local notation "S" => withRing (secret k) R

include t in
theorem test_bound :
    (testLaw rows).real {p | alert d (signal S ct W p.2 p.1)} ≤ price d k := by
  rw [testLaw,Coupled.mean_left (rowDist rows) (fun v q => alert d (signal S ct W q v))]
  refine (Finset.expect_le_expect (fun v _ => fixed rows t k R ct W d v)).trans ?_
  simp only [signs,← Finset.mul_expect,Finset.expect_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (positive_moment k.1)
    (negative_moment k.1)) (show 0 ≤ factor k d by unfold factor;positivity)).trans_eq ?_
  exact price_eq d k
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
