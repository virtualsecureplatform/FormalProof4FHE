module
public import FormalProof4FHE.TFHE.PBSMirrorBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable {f : Bool} {g d k m b n : ℕ}

theorem numeric (hc : check f d k m b) (hg : g ≤ m) :
    (reserve f g:ℝ) + g * total 45 d ≤ 1/2^b := by
  obtain ⟨_,_,_,hu,hb⟩ := of_decide_eq_true hc
  have he := (Rat.cast_le (K := ℝ)).mpr hb
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat] at he
  have ht : 0 ≤ total 45 d := by unfold total Address.bill bill; positivity
  exact le_trans (add_le_add (Rat.cast_le.mpr (reserve_mono f hg))
    (mul_le_mul (Nat.cast_le.mpr hg) (billed d k hu) ht (by positivity))) he

variable (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem certified_link (hc : check true d k m b)
    (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ 1/2^b := by
  obtain ⟨h₀,hd,hn,_⟩ := of_decide_eq_true hc
  refine (linked bits rows t h₀ hd os hl (hg.trans (hn rfl))).trans ?_
  have he := numeric hc hg
  simp only [reserve,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,
    Rat.cast_natCast,Rat.cast_ofNat] at he
  exact he

theorem certified (hc : check false d k m b)
    (os : List Op) (hg : (Cone.distinct n os).length ≤ m) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ 1/2^b := by
  obtain ⟨h₀,hd,_⟩ := of_decide_eq_true hc
  refine (fixed_circuit bits rows t h₀ hd os).trans ?_
  have he := numeric hc hg
  simp only [reserve,Bool.false_eq_true,ite_false,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_pow,Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_sub] at he
  exact he
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
