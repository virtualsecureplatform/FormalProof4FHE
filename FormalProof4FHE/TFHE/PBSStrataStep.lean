module
public import FormalProof4FHE.TFHE.PBSStrataOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Narrow (sourceAt regular prepared abnormal rate budget rank)
open Chronology (graph)
open Rooted (extra)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
variable {b e g i m : ℕ}

theorem orderly (h : (graph n os).Nodup) (hr : FanIn.regular G b)
    (he : 35 ≤ e) (hb : b+3*e ≤ 2635) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ os.length * (1/2^e) := by
  have hp : Narrow.budget G ((G).card * (1/2^e)) := ordered_price G (FanIn.order os n) hr he hb
  have hh : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  rw [hh] at hp
  exact Narrow.rank t bits rows os h (by positivity) hp

theorem single {c : ℝ} (H : Charge.Fee d c) (he : 35 ≤ e) (hh : (C).length+3*e ≤ 2634) :
    (F) (o::os) ≤ (F) os + c + (C).length * (1/2^e) := by
  obtain ⟨hc,hu,_⟩ := Rooted.properties n (o::os) [0]
  refine Rooted.incrementWith bits t d rows os o H (by positivity) ?_
  exact orderly bits t rows _ hc.2.1 (Rooted.regular _ _ _ hu) he (by simp only [List.length_cons,List.length_nil];omega)

theorem prefix_cost {c : ℝ} (H : Charge.Fee d c) (he : 35 ≤ e)
    (hh : (o::os).length+3*e ≤ 2634) :
    (F) (o::os) ≤ (F) os + c + (o::os).length * (1/2^e) := by
  have hg := (Rooted.properties n (o::os) [0]).2.2
  exact (single bits t d rows os o H he (by omega)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity)))
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
