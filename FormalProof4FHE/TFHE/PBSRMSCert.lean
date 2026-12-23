module
public import FormalProof4FHE.TFHE.PBSRMSCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable {q : Dyadic.Rate} {r g d k m n : ℕ} {b : ℚ}

theorem numeric (hc : withinBudget q r d k m b) (hg : g ≤ m) :
    1/2^896 + ((Precise.reserve true g:ℝ) + g * total q r 36 d) ≤ (b:ℝ) := by
  obtain ⟨_,_,_,_,hu,hb⟩ := of_decide_eq_true hc
  have he := (Rat.cast_le (K := ℝ)).mpr hb
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at he
  have ht := total_nonneg q r d
  refine le_trans (add_le_add ?_ (add_le_add (Rat.cast_le.mpr (Precise.reserve_mono true hg))
    (mul_le_mul (Nat.cast_le.mpr hg) (billed q r d k hu) ht (by positivity)))) he
  norm_num

theorem to_budget {z : ℕ} (hc : perGate q r d k z) (h₀ : 1 ≤ g) (hg : g ≤ 4933) :
    withinBudget q r d k g (g * (1/2^z)) := by
  obtain ⟨ha,he,hr,hu,hb⟩ := of_decide_eq_true hc
  apply decide_eq_true
  refine ⟨ha,he,hr,hg,hu,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (show 0 ≤ (g:ℚ) by positivity))
  rw [mul_add,mul_add]
  have hw := Precise.reserve_le true h₀ (le_refl g)
  exact add_le_add (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h₀))
    (add_le_add hw le_rfl)

variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem certified (hc : withinBudget q r d k m b) (os : List Op) (hl : route n os)
    (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  obtain ⟨h₀,hd,hr,hn,_⟩ := of_decide_eq_true hc
  refine (joint q r bits rows t hr h₀ hd os _
    (interrupted bits rows t os hl (hg.trans hn))).trans ?_
  have he := numeric hc hg
  simp only [Precise.reserve,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat] at he
  exact he

theorem grouped (hc : withinBudget q r d k m b) (os : List Op)
    (hl : (Cone.distinct n os).length ≤ 960) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (b:ℝ) := by
  have h₀ := (of_decide_eq_true hc).1
  refine (measureReal_mono ?_).trans (certified bits rows t hc _ (.inr ⟨Chronology.distinct n os,hl⟩) hg)
  exact fun v hv => Tilt.compact bits t h₀ os v hv
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
