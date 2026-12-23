module
public import FormalProof4FHE.TFHE.PBSHistoryOrbit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096


namespace Radius

/-- Numerical part of the blind-rotation row certificate only. The
probability of exceeding a proposed energy cap needs a separate proof. -/
def check (d cap bits : ℕ) :=
  fits bits (outputBudget stock joint.units Wide.lim.wide (1/d))
    ((630 * 6 * cap : ℕ) * stock.bkSD^2)

theorem stock_eq : check 42 512000 51 = fits 51 reserve (proxyFor true) := rfl

theorem current :
    check 42 512000 51 = true ∧ check 42 512000 52 = false ∧
    check 44 512000 41 = true ∧ check 44 512000 42 = false ∧
    check 48 512000 26 = true ∧ check 48 512000 27 = false := by decide +kernel

theorem cap44 : check 44 421990 51 = true ∧ check 44 421991 51 = false := by decide +kernel
theorem cap48 : check 48 279862 51 = true ∧ check 48 279863 51 = false := by decide +kernel

end Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
