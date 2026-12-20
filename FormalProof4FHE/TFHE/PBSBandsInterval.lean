module
public import FormalProof4FHE.TFHE.PBSBandsRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
variable (os : List Op) {p q k K b e m u g d : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

set_option exponentiation.threshold 8192
variable (Q : Margin.Quote d)

def covers (b e l g : ℕ) :=
  decide (55 ≤ d ∧ d ≤ 86 ∧ g ≤ 5517 ∧ Margin.usage Q ≤ 1/2^40 ∧
    ticket b e + AngleCount.overhead g ≤ l * (1/2^40 - Margin.usage Q))

theorem range {l : ℕ} (h : (graph n os).Nodup) (hf : Frontier.fits G k b)
    (hc : fits k b e m) (hr : covers Q b e l g) (hl : l ≤ os.length) (hg : os.length ≤ g) :
    (F) os ≤ os.length * (1/2^40) := by
  obtain ⟨h₀,hd,hn,hf',hb⟩ := of_decide_eq_true hr
  have he := (add_le_add le_rfl (AngleCount.mono hg)).trans (hb.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (sub_nonneg.mpr hf')))
  rw [mul_sub] at he
  have hh : bill Q b e os.length ≤ os.length * (1/2^40) := by
    rw [bill,AngleCount.bill,←add_assoc]
    exact le_sub_iff_add_le.mp he
  have hu := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hu
  exact (bound bits t rows os Q h₀ (by omega) h hf hc (hg.trans hn)).trans hu

theorem interval {l : ℕ} (h : (graph n os).Nodup) (hf : Frontier.fits G k b)
    (hc : fits k b e m) (hl : covers Q b e 2453 l) (hr : covers Q b e (l+1) g)
    (hg : os.length ≤ g) : (F) os ≤ os.length * (1/2^40) := by
  by_cases hx : os.length ≤ 2452
  · obtain ⟨h₀,hd,_⟩ := of_decide_eq_true hl
    refine (measureReal_mono (Margin.shrink bits t (by omega : 42 ≤ d) hd os)).trans ?_
    exact (Narrow.per86 bits t rows os ((Chronology.size n os).trans hx)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
  by_cases hs : os.length ≤ l
  · exact range bits t rows os Q h hf hc hl (by omega) hs
  exact range bits t rows os Q h hf hc hr (by omega) hg
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
