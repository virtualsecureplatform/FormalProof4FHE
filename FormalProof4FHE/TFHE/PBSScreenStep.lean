module
public import FormalProof4FHE.TFHE.PBSScreenCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Screen
open Triple.Dormant
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "F" => fun b => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d b))

local notation "B" => Offset.baseline t d bits rows
local notation "C" => Offset.correction t d bits rows

def term :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    Offset.entry t d a.1 (Hybrid.source bits) (Hybrid.input bits a) (os.reverse ++ [o])

theorem correction_step : C (o::os) = C os + term t d bits rows os o := by
  unfold Offset.correction term
  simp only [Endpoint.prefixes,Hybrid.mean_add]

theorem base_zero : B [] = 0 := by
  unfold Offset.baseline
  simp only [Endpoint.idealMass,Endpoint.miss,List.reverse_nil,Endpoint.clean,
    not_true_eq_false,flag_false (by simp : ¬False),Logged.normalized]
  simp

theorem base_mono : B os ≤ B (o::os) := by
  refine Hybrid.mean_le rows fun a => ?_
  rw [List.reverse_cons,Endpoint.addIdeal]
  exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem base_positive : 0 ≤ B os := by
  induction os with
  | nil => exact (base_zero t d bits rows).symm.le
  | cons o os ih => exact ih.trans (base_mono t d bits rows os o)

theorem step (hd : 42 ≤ d) :
    (F) (o::os) = (F) os + (B (o::os) - B os) + term t d bits rows os o := by
  dsimp only
  rw [Offset.exact_risk t d bits rows (o::os) hd,Offset.exact_risk t d bits rows os hd,
    correction_step]
  ring

theorem term_paid (hd : 42 ≤ d) (hu : d ≤ 76) (hp : paid n os o) :
    term t d bits rows os o ≤ 1/2^40 := by
  have h := charge t d bits rows os o hd hu hp
  rw [step t d bits rows os o hd] at h
  linarith only [h,base_mono t d bits rows os o]

theorem interval {p q : ℕ} (H : Hybrid.Budget d p q) :
    C os ≤ (F) os ∧ (F) os ≤ C os + os.length * (1/2^p) := by
  dsimp only
  rw [Offset.exact_risk t d bits rows os H.low,add_comm]
  exact ⟨le_add_of_nonneg_right (base_positive t d bits rows os),
    add_le_add le_rfl (Offset.base_le t d bits rows os H)⟩
end Circuit.Screen
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
