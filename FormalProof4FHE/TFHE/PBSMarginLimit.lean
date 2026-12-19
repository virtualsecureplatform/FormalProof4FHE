module
public import FormalProof4FHE.TFHE.PBSMarginEstimate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
/-- A bound on the rotation averaged over the secret.
The estimate inside the product law is for one fixed cell. -/
structure Limit (d : ℕ) (b : ℝ) where
  atKey : Secret → ℝ
  nonnegative : ∀ k, 0 ≤ atKey k
  mean : (𝔼 k, atKey k) ≤ b
  inside : ∀ k t v j (rows : RowLaws stock), ActiveKey (secret k) →
    511 * (𝔼 R, (rowDist rows).real (Set.ofPred (Spectral.extreme (secret k) t v j d R))) ≤
      atKey k

variable {d : ℕ} {b : ℝ}

def limit (r : Rate) (n d : ℕ) (hn : n ≤ 222) (h : bill r n d ≤ b) : Limit d b where
  atKey k := 511 * cell r n d k
  nonnegative _ := by unfold cell; positivity
  mean := by rw [← Finset.mul_expect]; exact (rate r n d).trans h
  inside k t v j l ha := mul_le_mul_of_nonneg_left (cell_bound r n d _ t v j l hn ha) (by norm_num)

variable (L : Limit d b) (k : Secret) (t : Twiddles) (i j : Bool) (laws : RowLaws stock)
local notation "S" => secret k

theorem possible (ha : ActiveKey S) (v : Vector) :
    (𝔼 R, (rowDist laws).real {r | Spectral.possible S t R r i j v d}) ≤ L.atKey k := by
  let f := fun l R => Set.ofPred (Spectral.extreme S t v (offsets i j S v l) d R)
  refine le_trans (b := 𝔼 R, ∑ l, (rowDist laws).real (f l R)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => ?_
    refine le_trans ?_ (measureReal_iUnion_fintype_le (μ := rowDist laws) (fun l => f l R))
    exact measureReal_mono (fun r hr => Set.mem_iUnion.mpr hr) (measure_ne_top _ _)
  rw [Finset.expect_sum_comm]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 511)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun l _ => L.inside k t v (offsets i j S v l) laws ha).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem rotation_bound (a c : Tree) (ha : ActiveKey S) :
    (law laws).real {p | Spectral.event S t p.1 p.2.2 a c i j p.2.1 d} ≤ L.atKey k := by
  rw [law,Coupled.mean_left (dist laws) (fun R p => Spectral.event S t R p.2 a c i j p.1 d)]
  refine (Finset.expect_le_expect fun R _ => Spectral.selected_bound d S t a c i j laws R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible L k t i j laws ha v
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
