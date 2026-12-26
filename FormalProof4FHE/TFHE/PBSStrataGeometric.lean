module
public import FormalProof4FHE.TFHE.PBSStrataStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
variable {b e g i m : ℕ}

open Rooted (tail_step gain rollover)
theorem geometric {c : ℝ} (H : Charge.Fee d c) (hi : i < 3) (he : 35 ≤ e)
    (hh : os.length+i+3*e ≤ 2634) :
    (F) os ≤ os.length * (c + Rooted.extra 3 e i) := by
  induction os generalizing e i with
  | nil => simp [Rooted.base bits t d rows]
  | cons o ps ih =>
    have ht := prefix_cost bits t d rows ps o H he (by omega)
    rw [List.length_cons,Nat.cast_succ] at ht ⊢
    rw [List.length_cons] at hh
    by_cases hx : i+1 < 3
    · exact tail_step _ _ _ _ _ (by unfold Rooted.extra;positivity)
        (gain hx) (ih hx he (by omega)) ht
    exact tail_step _ _ _ _ _ (by unfold Rooted.extra;positivity)
      (rollover (show i+1 = 3 by omega)) (ih (by decide : 0 < 3) (Nat.le_succ_of_le he)
        (by omega)) ht

theorem all {c : ℝ} (H : Charge.Fee d c) (hi : i < 3) (he : 35 ≤ e)
    (hh : (D).length+i+3*e ≤ 2634) :
    (F) os ≤ (D).length * (c + Rooted.extra 3 e i) :=
  (measureReal_mono (Profile.compact bits t H.low os)).trans (geometric bits t d rows _ H hi he hh)
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
