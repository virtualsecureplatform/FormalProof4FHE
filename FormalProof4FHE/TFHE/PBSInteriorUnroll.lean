module
public import FormalProof4FHE.TFHE.PBSInteriorSlice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame Key)
variable (rows : RowLaws stock) (t : Twiddles) (z w y : Frame) (i : Bool) (d l : ℕ)
  (k : Secret) (R : RingTape)
local notation "μ" => dist rows
local notation "ν" => rowDist rows

theorem conditional :
    (μ).real {p | joint t z w y i d l (k,R,p)} ≤
      Address.price d k * (ν).real {r | selected t y i d l (k,R,0,r)} := by
  rw [← (Merge.unroll rows).hasLaw.measureReal_eq
    (p := fun p => joint t z w y i d l (k,R,p)) ((Set.to_countable _).measurableSet)]
  let F := fun r (p : Point) =>
    Merge.warning k R (combined t z w (k,R,0,r)) d (p.1,blend r p.2)
  refine le_trans ?_ (sliced ν μ (fun r => selected t y i d l (k,R,0,r))
    F (fun r => Merge.charge rows t k R _ d r))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ⟨r,V,u⟩
  simp only [Set.mem_ofPred_eq,joint,warning,fixed_band,fixed_request,F]
  exact id

theorem unrestricted :
    (Merge.keys rows).real (Set.ofPred (warning t z w d)) ≤ Address.bill d := by
  rw [Merge.keys,Coupled.mean_left (History.law rows) (fun k w' => warning t z w d (k,w'))]
  refine le_trans ?_ (Address.average d)
  refine Finset.expect_le_expect fun k _ => ?_
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro R
  rw [← (Merge.unroll rows).hasLaw.measureReal_eq
    (p := fun p => warning t z w d (k,R,p)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro r
  simp only [warning,fixed_request]
  exact Merge.charge rows t k R (combined t z w (k,R,0,r)) d r
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
