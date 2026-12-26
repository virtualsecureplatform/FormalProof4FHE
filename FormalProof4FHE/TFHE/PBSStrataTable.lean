module
public import FormalProof4FHE.TFHE.PBSStrataQuote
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
open Rooted (extra)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
variable {b e g i m : ℕ}

theorem per83 (h : (D).length ≤ 2505) :
    (P).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ (D).length * (1/2^40) :=
  per Compensated.at83 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem per84 (h : (D).length ≤ 2505) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ (D).length * (1/2^40) :=
  per Compensated.at84 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem per85 (h : (D).length ≤ 2504) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ (D).length * (1/2^40) :=
  per Compensated.at85 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem per86 (h : (D).length ≤ 2496) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ (D).length * (1/2^40) :=
  per Compensated.at86 bits t rows os (by decide) h (by decide) (by decide +kernel)

theorem joint76 (h : (D).length ≤ 2472) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show cost Compensated.at76 2472 ≤ 1/2^40 by decide +kernel)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (distinct Compensated.at76 bits t rows os (by decide) h (by decide)).trans hr

theorem joint77 (h : (D).length ≤ 2471) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show cost Compensated.at77 2471 ≤ 1/2^40 by decide +kernel)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (distinct Compensated.at77 bits t rows os (by decide) h (by decide)).trans hr

theorem joint78 (h : (D).length ≤ 2470) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show cost Compensated.at78 2470 ≤ 1/2^40 by decide +kernel)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (distinct Compensated.at78 bits t rows os (by decide) h (by decide)).trans hr
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
