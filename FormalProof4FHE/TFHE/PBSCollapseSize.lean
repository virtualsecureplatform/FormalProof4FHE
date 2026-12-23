module
public import FormalProof4FHE.TFHE.PBSCollapseReach
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Collapse
open Triple.Dormant
set_option exponentiation.threshold 16384

/-- Same number of points as the frame space. This comparison only
concerns cardinality, not the TFHE state transition or its law. -/
abbrev points : ℕ := 2048 * 2049^630

theorem size : Fintype.card Merge.Frame = points := by
  simp only [Merge.Frame,Transport.Angles,RoundIdx,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rfl

theorem large : 2^6941 ≤ points := by decide +kernel
theorem upper : points ≤ 2^6942 := by decide +kernel

theorem tiny (x : Fin points) :
    (𝔼 s : Key points, flag (event s x)) ≤ (1:ℝ)/2^6941 := by
  rw [rare]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)

theorem early (x : Fin points) (j : ℕ) (hj : j ≤ 5176) :
    (𝔼 s : Key points, flag (Backward.reach advance event anyState (j+1) s x)) ≤
      (1:ℝ)/2^1765 := by
  refine (window x j).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show j+1765 ≤ 6941 by omega)).trans large

theorem fails (s : Key points) (x : Fin points) :
    event s ((advance s)^[6942] x) :=
  certain s x _ upper

theorem incompatible (x : Fin points) :
    (6944:ℝ)/2^40 <
      𝔼 s : Key points, flag (Backward.reach advance event anyState 6943 s x) := by
  have he (s : Key points) : Backward.reach advance event anyState 6943 s x :=
    (reach s x 6942).mpr ((s x).isLt.trans_le upper)
  simp only [flag_true (he _),Fintype.expect_const]
  norm_num
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
