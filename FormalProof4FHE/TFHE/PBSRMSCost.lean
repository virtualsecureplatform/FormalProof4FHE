module
public import FormalProof4FHE.TFHE.PBSRMSCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable (q : Dyadic.Rate) (n : ℕ) (d : ℕ) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock)

theorem possible_bound (hn : n ≤ 222) (ha : ActiveKey s)
    (v : Vector) :
    (𝔼 R, (rowDist rows).real {r | Spectral.possible s t R r i j v d}) ≤
      511*(2*Real.exp (Dyadic.weighted q s (γ q)-threshold q n d) + 1/2^n) := by
  let f := fun k R => Set.ofPred (Spectral.extreme s t v (offsets i j s v k) d R)
  refine le_trans (b := 𝔼 R, ∑ k, (rowDist rows).real (f k R)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => ?_
    refine le_trans ?_ (measureReal_iUnion_fintype_le (μ := rowDist rows) (fun k => f k R))
    exact measureReal_mono (fun r hr => Set.mem_iUnion.mpr hr) (measure_ne_top _ _)
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => cell_bound q n d s t v (offsets i j s v k) rows hn ha)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem rotation_bound (hn : n ≤ 222) (ha : ActiveKey s) :
    (law rows).real {p | Spectral.event s t p.1 p.2.2 a b i j p.2.1 d} ≤
      511*(2*Real.exp (Dyadic.weighted q s (γ q)-threshold q n d) + 1/2^n) := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => Spectral.event s t R p.2 a b i j p.1 d)]
  refine (Finset.expect_le_expect fun R _ => Spectral.selected_bound d s t a b i j rows R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible_bound q n d s t i j rows hn ha v

def cost (k : Secret) :=
  511*(2*Real.exp (Dyadic.weighted q (secret k) (γ q)-threshold q n d) + 1/2^n)

def bill := 511*(2*Real.exp (Dyadic.premium q (γ q)-threshold q n d) + 1/2^n)

theorem rate : (𝔼 k : Secret, cost q n d k) ≤ bill q n d := by
  simp only [cost,bill,Real.exp_sub,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect,← Finset.expect_div]
  gcongr
  exact Dyadic.joint_mean _ _
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
