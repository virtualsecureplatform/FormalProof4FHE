module
public import FormalProof4FHE.TFHE.PBSPreciseTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Engine
variable (f : Arithmetic) (a b : Row stock → Poly)

theorem packed_error (i : Half) :
    ‖f.batch a b i - ∑ r, f.encode (a r) i * f.encode (b r) i‖ ≤
      12*u * ∑ r, ‖f.encode (a r) i‖ * ‖f.encode (b r) i‖ := by
  have ht := dot_total f (fun r => f.encode (a r) i) (fun r => f.encode (b r) i)
    (reversedRows stock) (reversedRows_unique _)
  rw [reversedRows_all,show (reversedRows stock).length = 6 from rfl] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right six (Finset.sum_nonneg fun _ _ => by positivity))

theorem expanded (k : Index) :
    ‖expand (f.batch a b) k -
      dotFD (expand ∘ f.encode ∘ a) (expand ∘ f.encode ∘ b) k‖ ≤
        12*u * products (expand ∘ f.encode ∘ a) (expand ∘ f.encode ∘ b) k := by
  obtain ⟨m,rfl⟩ := frequencies.surjective k
  cases m with
  | inl i =>
    change ‖expand _ (even i) - dotFD _ _ (even i)‖ ≤ 12*u * products _ _ (even i)
    simpa only [dotFD, products, Function.comp_apply, even_eq] using packed_error f a b i
  | inr i =>
    change ‖expand _ (mirror i) - dotFD _ _ (mirror i)‖ ≤ 12*u * products _ _ (mirror i)
    simpa only [dotFD, products, Function.comp_apply, mirror_eq, ← map_mul, ← map_sum,
      ← map_sub, Complex.norm_conj] using packed_error f a b i
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
