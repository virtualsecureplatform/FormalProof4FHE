module
public import FormalProof4FHE.TFHE.PBSFrontierSequence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

/-- Stop the geometric estimate at m and sum the next l actual prefix lengths. -/
def exactTail (c : ℚ) (m : ℕ) : ℕ → ℚ
  | 0 => m * (c + ((8-Estimate.offset m : ℕ):ℚ) * (1/2^(Estimate.exponent m)))
  | l+1 => exactTail c m l + c + (m+l+1:ℕ) * (1/2^(Estimate.exponent (m+l+1)))

theorem tail_bound {c : ℚ} {l : ℕ} (H : Charge.Fee d c)
    (h : os.length = m+l) (hg : os.length ≤ 2471) :
    (F) os ≤ exactTail c m l := by
  induction l generalizing os with
  | zero =>
    have hi : Estimate.offset m < 4 := Nat.mod_lt _ (by decide)
    have he : os.length + Estimate.offset m + 4*Estimate.exponent m ≤ 2471 := by
      unfold Estimate.offset Estimate.exponent;omega
    have hh := Rooted.geometricWith bits t d rows os H DoubleView.plan hi he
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
      have he : (a::ps).length+4*Estimate.exponent (m+l+1) ≤ 2471 := by
        unfold Estimate.exponent;rw [List.length_cons];omega
      refine (Rooted.prefix_priceWith bits t d rows ps a H DoubleView.plan he).trans ?_
      rw [exactTail,List.length_cons,hp]
      push_cast
      exact add_le_add (add_le_add (ih _ hp (by omega)) le_rfl) le_rfl

theorem at2299 (h : os.length = 2299) :
    (P).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤ os.length * (1/2^40) := by
  have hh := tail_bound bits t 80 rows os (m := 2291) (l := 8)
    (Charge.quote Compensated.at80 (by decide)) h (by omega)
  have hc : exactTail (Charge.rate Compensated.at80) 2291 8 ≤ (2299:ℚ)*(1/2^40) :=
    by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hr
  rw [h]
  push_cast
  exact hh.trans hr

theorem per80 (h : (Cone.distinct n os).length ≤ 2299) :
    (P).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤
      (Cone.distinct n os).length * (1/2^40) := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · exact (measureReal_mono (Margin.shrink bits t (by decide) (by decide : 80 ≤ 83) os)).trans
      (Estimate.per83 bits t rows os (by omega))
  exact (measureReal_mono (Profile.compact bits t (by decide) os)).trans
    (at2299 bits t rows _ h)
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
