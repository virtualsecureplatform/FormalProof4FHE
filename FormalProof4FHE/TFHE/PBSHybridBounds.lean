module
public import FormalProof4FHE.TFHE.PBSHybridCountCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows
variable {p q : ℕ}
local notation "P" => stockLaw rows (n+1)
variable (os : List Op)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "C" => shared t d bits rows os

theorem local_bound (H : Budget d p q) :
    0 ≤ localCost t d bits rows os ∧
      localCost t d bits rows os ≤ estimate p q (pairs os) os.length := by
  simpa only [localCost,pairs,List.length_reverse] using charge_bound t d bits rows H os.reverse []

theorem interval (H : Budget d p q) :
    C ≤ F ∧ F ≤ C + estimate p q (pairs os) os.length := by
  rw [identity t d bits rows H.low,add_comm]
  have h := local_bound t d bits rows os H
  exact ⟨le_add_of_nonneg_right h.1,add_le_add le_rfl h.2⟩

theorem sandwich (H : Budget d p q) :
    C ≤ F ∧ F ≤ C + os.length * (1/2^p) := by
  have h := interval t d bits rows os H
  exact ⟨h.1,h.2.trans (add_le_add le_rfl (estimate_le H.finer _ _ (pairs_le os)))⟩

theorem narrow (H : Budget d p q) (h : pairs os = 0) :
    C ≤ F ∧ F ≤ C + os.length * (1/2^q) := by
  simpa only [h,estimate,Nat.cast_zero,zero_mul,sub_zero,zero_add] using interval t d bits rows os H

theorem sufficient (H : Budget d p q)
    (h : C ≤ os.length * (1/2^40) - estimate p q (pairs os) os.length) :
    F ≤ os.length * (1/2^40) :=
  (interval t d bits rows os H).2.trans (le_sub_iff_add_le.mp h)

theorem uniform_sufficient (H : Budget d p q) (h : C ≤ os.length * (1/2^40 - 1/2^p)) :
    F ≤ os.length * (1/2^40) := by
  rw [mul_sub] at h
  exact (sandwich t d bits rows os H).2.trans (le_sub_iff_add_le.mp h)

theorem necessary (H : Budget d p q) (h : F ≤ os.length * (1/2^40)) :
    C ≤ os.length * (1/2^40) :=
  (interval t d bits rows os H).1.trans h
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
