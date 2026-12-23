module
public import FormalProof4FHE.TFHE.PBSColumnLawAffine
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ColumnLaw
open Double Triple.Dormant Transcript
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem replace_one (f : (RoundIdx → X) → ℝ) (i : RoundIdx) :
    (𝔼 u, f u) = 𝔼 u, 𝔼 a, f (Function.update u i a) := by
  have h := Padded.vary (α := fun _ => X) i
    (fun u a => f (Function.update u i a)) (by
      intro u a w
      rw [Function.update_idem])
  simpa only [Function.update_eq_self] using h

theorem exchange (f g : (RoundIdx → X) → (RoundIdx → Y) → ℝ) (i : RoundIdx)
    {δ : ℝ} (h : ∀ u v, (𝔼 y, f u (Function.update v i y)) ≤
        (𝔼 x, g (Function.update u i x) v) + δ) :
    (𝔼 u, 𝔼 v, f u v) ≤ (𝔼 u, 𝔼 v, g u v) + δ := by
  rw [replace_one (fun u => 𝔼 v, g u v) i,←Fintype.expect_const (ι := RoundIdx → X) δ,
    ←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun u _ => ?_
  rw [replace_one (f u) i,Finset.expect_comm
    (f := fun x v => g (Function.update u i x) v),
    ←Fintype.expect_const (ι := RoundIdx → Y) δ,←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun v _ => h u v
end Circuit.ColumnLaw
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
