module
public import FormalProof4FHE.TFHE.PBSStrataTable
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

/-- Stop the geometric estimate at m and sum the next l actual prefix lengths. -/
def exactTail (c : ℚ) (m : ℕ) : ℕ → ℚ
  | 0 => m * (c + ((6-offset m : ℕ):ℚ) * (1/2^(exponent m)))
  | l+1 => exactTail c m l + c + (m+l+1:ℕ) * (1/2^(exponent (m+l+1)))

theorem tail_bound {c : ℚ} {l : ℕ} (H : Charge.Fee d c)
    (h : os.length = m+l) (hg : os.length ≤ 2529) :
    (F) os ≤ exactTail c m l := by
  induction l generalizing os with
  | zero =>
    have hi : offset m < 3 := Nat.mod_lt _ (by decide)
    have he : os.length + offset m + 3*exponent m ≤ 2634 := by
      unfold offset exponent;omega
    have hh := geometric bits t d rows os H hi (by unfold exponent;omega) he
    rw [exactTail]
    push_cast
    rw [Nat.add_zero] at h
    rw [h,Rooted.extra] at hh
    exact hh
  | succ l ih =>
    cases os with
    | nil => simp at h
    | cons a ps =>
      rw [List.length_cons] at h hg
      have hp : ps.length = m+l := by omega
      have he : (a::ps).length+3*exponent (m+l+1) ≤ 2634 := by
        unfold exponent;rw [List.length_cons];omega
      refine (prefix_cost bits t d rows ps a H (by unfold exponent;omega) he).trans ?_
      rw [exactTail,List.length_cons,hp]
      push_cast
      exact add_le_add (add_le_add (ih _ hp (by omega)) le_rfl) le_rfl

theorem at2506 (h : os.length = 2506) :
    (P).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤ os.length * (1/2^40) := by
  have hh := tail_bound bits t 79 rows os (m := 2498) (l := 8)
    (Charge.quote Compensated.at79 (by decide)) h (by omega)
  have hc : exactTail (Charge.rate Compensated.at79) 2498 8 ≤ (2506:ℚ)*(1/2^40) :=
    by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hr
  rw [h]
  push_cast
  exact hh.trans hr

theorem per79 (h : (Cone.distinct n os).length ≤ 2506) :
    (P).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤
      (Cone.distinct n os).length * (1/2^40) := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · exact (measureReal_mono (Margin.shrink bits t (by decide) (by decide : 79 ≤ 84) os)).trans
      (per84 bits t rows os (by omega))
  exact (measureReal_mono (Profile.compact bits t (by decide) os)).trans
    (at2506 bits t rows _ h)
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
