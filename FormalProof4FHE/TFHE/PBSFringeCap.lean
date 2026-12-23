module
public import FormalProof4FHE.TFHE.PBSFringeTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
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

theorem smaller (h : (graph n os).Nodup) (hr : FanIn.regular G (os.length+1))
    (he : 35 ≤ e) (hb : os.length+3*e ≤ 2652) :
    (P).real (Set.ofPred (Fiber.broke bits t os)) ≤ 68 * (1/2^e) := by
  have hh : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  exact rank t bits rows os h (by positivity)
    (capped G (FanIn.order os n) hr he (by omega) (by omega))

theorem increment {c : ℝ} (H : Charge.Fee d c) (he : 35 ≤ e)
    (hh : (o::os).length+3*e ≤ 2652) :
    (F) (o::os) ≤ (F) os + c + 68 * (1/2^e) := by
  obtain ⟨hc,hu,hg⟩ := Rooted.properties n (o::os) [0]
  refine Rooted.incrementWith bits t d rows os o H (by positivity) ?_
  exact smaller bits t rows _ hc.2.1 (Rooted.regular _ _ _ hu) he (by omega)

theorem bounded {c : ℝ} (H : Charge.Fee d c) (he : 35 ≤ e)
    (hh : (o::os).length+3*e ≤ 2652) (hk : min (o::os).length 68 ≤ m) :
    (F) (o::os) ≤ (F) os + c + m * (1/2^e) := by
  rcases min_le_iff.mp hk with h|h
  · exact (prefix_cost bits t d rows os o H he hh).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)))
  exact (increment bits t d rows os o H he hh).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)))
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
