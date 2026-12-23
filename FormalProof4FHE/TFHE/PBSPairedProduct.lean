module
public import FormalProof4FHE.TFHE.PBSPairedNormalize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Frame)
variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  (P : X → Prop) (Q : Y → Prop) (f : X → Frame) (g : Y → Frame)

/-- Collision cost at a single fixed key. -/
def collision (ν : Measure X) (P : X → Prop) (f : X → Frame) :=
  (Fintype.card Frame:ℝ) * (ν.prod ν).real (Set.ofPred (Merge.together P f))

theorem product :
    (Fintype.card (Frame × Frame):ℝ) *
      ((ν.prod ρ).prod (ν.prod ρ)).real
        (Set.ofPred (Merge.together (fun p => P p.1 ∧ Q p.2) (fun p => (f p.1,g p.2)))) =
      collision ν P f * collision ρ Q g := by
  have h (z w : Frame) :
      Transport.mass (ν.prod ρ) (fun p => P p.1 ∧ Q p.2) (fun p => (f p.1,g p.2)) (z,w) =
      Transport.mass ν P f z * Transport.mass ρ Q g w := by
    unfold Transport.mass
    rw [←measureReal_prod_prod]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_prod]
    tauto
  rw [collision,collision,Merge.pairs,Merge.pairs,Merge.pairs,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type]
  simp only [h,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  ring
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
