module
public import FormalProof4FHE.TFHE.PBSFringeMono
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

theorem per {d : ℕ} (Q : Margin.Quote d) (hd : 55 ≤ d) {m : ℕ}
    (hs : (D).length ≤ m) (hm : m ≤ 2547) (hb : each Q m ≤ 1/2^40) :
    (P).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (D).length * (1/2^40) := by
  have hh := (price_mono Q hs (by omega)).trans hb
  have hr := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  refine (distinct Q bits t rows os hd le_rfl (hs.trans hm)).trans ?_
  rw [cost,Rat.cast_mul,Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem per82 (h : (D).length ≤ 2539) :
    (P).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤ (D).length * (1/2^40) :=
  per bits t rows os Compensated.at82 (by decide) h (by decide) (by decide +kernel)

theorem per84 (h : (D).length ≤ 2539) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ (D).length * (1/2^40) :=
  per bits t rows os Compensated.at84 (by decide) h (by decide) (by decide +kernel)

theorem per85 (h : (D).length ≤ 2538) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ (D).length * (1/2^40) :=
  per bits t rows os Compensated.at85 (by decide) h (by decide) (by decide +kernel)

theorem per86 (h : (D).length ≤ 2530) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ (D).length * (1/2^40) :=
  per bits t rows os Compensated.at86 (by decide) h (by decide) (by decide +kernel)

theorem joint77 (h : (D).length ≤ 2505) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show cost Compensated.at77 2505 ≤ 1/2^40 by decide +kernel)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (distinct Compensated.at77 bits t rows os (by decide) h (by decide)).trans hr

theorem joint78 (h : (D).length ≤ 2503) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have hr := (Rat.cast_le (K := ℝ)).mpr (show cost Compensated.at78 2503 ≤ 1/2^40 by decide +kernel)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (distinct Compensated.at78 bits t rows os (by decide) h (by decide)).trans hr
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
