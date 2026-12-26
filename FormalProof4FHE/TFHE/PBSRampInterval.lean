module
public import FormalProof4FHE.TFHE.PBSRampBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ramp
open Double Triple.Dormant Fiber Cascade
open Opening (early profile cached)
open Chronology (graph)
variable {n a b e j k d l m : ℕ} {u : ℚ}
variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun os => Measure.real P (Set.ofPred (Tilt.failure bits t d os))

variable (Q : Margin.Quote d) (os tail : List Op)
local notation "D" => Cone.distinct n (tail++os)

theorem joint (hf : fits Q a b e j k l m (1/2^40))
    (hc : Frontier.continues tail) (ha : os.length ≤ a) (hg : (D).length ≤ m) :
    (F) (tail++os) ≤ 1/2^40 := by
  have he := certified bits rows t Q hf _ (Cascade.extend a os tail ha hc) hg
  push_cast at he
  exact he

theorem interval (hp : Bands.covers Q b e 2453 l) (hb : Bands.fits a b e j)
    (hs : Taper.enough a k l m (Bands.ticket b e)
      ((l+1:ℕ)*(1/2^40-Margin.usage Q)))
    (hc : Frontier.continues tail) (ha : os.length ≤ a) (hg : (D).length ≤ m) :
    (F) (tail++os) ≤ (D).length * (1/2^40) := by
  have hl := (cached (n:=n) _ (Cascade.extend a os tail ha hc)).1
  have hn := Chronology.distinct n (tail++os)
  obtain ⟨h₀,hd,hu,hf,_⟩ := of_decide_eq_true hp
  have h₁ : 42 ≤ d := by omega
  by_cases hx : (D).length ≤ 2452
  · exact (measureReal_mono (Margin.shrink bits t h₁ hd _)).trans
      (Narrow.per86 bits t rows _ hx)
  refine (measureReal_mono (Profile.compact bits t h₁ _)).trans ?_
  by_cases he : (D).length ≤ l
  · exact Bands.range bits t rows _ Q hn (profile _ hl) hb hp (by omega) he
  have hu' := Taper.routed Q bits rows t h₀ (by omega) hs _ hl hg
    (early bits rows t _ hl hn hb hu)
  have hm := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show l+1 ≤ (D).length by omega) : ((l+1:ℕ):ℚ) ≤ (D).length) (sub_nonneg.mpr hf)
  rw [mul_sub ((D).length:ℚ)] at hm
  have hv := hu'.trans (Rat.cast_le.mpr (le_sub_iff_add_le.mp hm))
  push_cast at hv
  exact hv
end Circuit.Ramp
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
