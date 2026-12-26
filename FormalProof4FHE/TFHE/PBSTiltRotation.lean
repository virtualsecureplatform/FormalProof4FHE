module
public import FormalProof4FHE.TFHE.PBSTiltCell
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
open Coupled (extreme)

variable (d : ℕ) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock)

theorem possible_bound (ha : ActiveKey s)
    (v : Vector) :
    (𝔼 R, (rowDist rows).real {r | Coupled.possible s t R r i j v d}) ≤
      511*(2*Real.exp (charge s-threshold d) + 9/2^63) := by
  let f := fun k R => Set.ofPred (extreme s t v (offsets i j s v k) d R)
  refine le_trans (b := 𝔼 R, ∑ k, (rowDist rows).real (f k R)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => ?_
    refine le_trans ?_ (measureReal_iUnion_fintype_le (μ := rowDist rows) (fun k => f k R))
    exact measureReal_mono (fun r hr => Set.mem_iUnion.mpr hr) (measure_ne_top _ _)
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => cell_bound d s t v (offsets i j s v k) rows ha)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem small_bound (ha : ActiveKey s) :
    (law rows).real {p | Coupled.event s t p.1 p.2.2 a b i j p.2.1 d} ≤
      511*(2*Real.exp (charge s-threshold d) + 9/2^63) := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => Coupled.event s t R p.2 a b i j p.1 d)]
  refine (Finset.expect_le_expect fun R _ => Coupled.selected_bound ⟨⟨0,0,d⟩,0⟩ s t a b i j rows R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible_bound d s t i j rows ha v

theorem rotation_bound (ha : ActiveKey s) :
    (law rows).real {p | FourStep.event s t p.1 p.2.2 a b i j p.2.1 d} ≤
      511*(2*Real.exp (charge s-threshold d) + 9/2^63) := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => FourStep.event s t R p.2 a b i j p.1 d)]
  refine (Finset.expect_le_expect fun R _ => FourStep.selected_bound ⟨⟨0,0,d⟩,0⟩ s t a b i j rows R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => possible_bound d s t i j rows ha v

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
