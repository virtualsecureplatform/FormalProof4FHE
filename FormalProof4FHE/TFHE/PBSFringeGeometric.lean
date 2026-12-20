module
public import FormalProof4FHE.TFHE.PBSFringeCap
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

open Rooted (gain rollover)

theorem combine {u z x l k y t s : ℝ} (he : y+z = x) (hs : s ≤ l*u+k*y)
    (ht : t ≤ s+u+k*z) : t ≤ (l+1)*u+k*x := by
  rw [← he]
  linarith only [hs,ht]

theorem geometric {c : ℝ} (H : Charge.Fee d c) (hi : i < 3) (he : 35 ≤ e)
    (hh : os.length+i+3*e ≤ 2652) (hk : min os.length 68 ≤ m) :
    (F) os ≤ os.length * c + m * Rooted.extra 3 e i := by
  induction os generalizing e i with
  | nil =>
    simp only [Rooted.base bits t d rows,List.length_nil,Nat.cast_zero,zero_mul,zero_add]
    unfold Rooted.extra
    positivity
  | cons o ps ih =>
    have ht := bounded bits t d rows ps o H he (by omega) hk
    rw [List.length_cons,Nat.cast_succ]
    rw [List.length_cons] at hh hk
    by_cases hx : i+1 < 3
    · exact combine (gain hx) (ih hx he (by omega) (by omega)) ht
    exact combine (rollover (show i+1 = 3 by omega))
      (ih (by decide : 0 < 3) (Nat.le_succ_of_le he) (by omega) (by omega)) ht
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
