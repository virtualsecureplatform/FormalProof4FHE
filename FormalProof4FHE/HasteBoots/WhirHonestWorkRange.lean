module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkChecked
public import FormalProof4FHE.HasteBoots.WhirHonestWorkScale

@[expose] public section
/-! Explicit bounds for the original single-submission game with a variable adversary budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkRange
open InputIndexedOracle
open WhirHonestWorkScale (estimate fits combine large)
open WhirHonestWorkChecked (forged sound)
open WhirHonestStreamPrice (cap)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open OracleProgram (Program)
noncomputable section

theorem middle (Q : ℕ) (lo : 2^45 ≤ Q) :
    estimate (Q + cap) (Q + cap) ≤ (Q : ENNReal) / 2^128 := by
  by_cases small : Q + cap ≤ 2^120
  · apply fits
    have h := Nat.mul_le_mul_left (Q + cap) small
    unfold cap at *
    linarith only [lo,h]
  · apply large
    unfold cap at *
    linarith only [small]

theorem originalEstimate :
    estimate (2^42 + cap) (2^42 + cap) ≤ 1 / 2^84 := by
  have h := fits (2^42 + cap) (2^42 + cap) (2^44) (by decide +kernel)
  refine h.trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  norm_num

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ)
    {X : Type} (p : Program X) (route : X → Request)

theorem ranked (size : r.n ≤ 2^22) (Q t : ℕ) (hi : Q + cap ≤ 2^128 + 2^120) :
    law (forged r parse fuel p route Q ∩
      {u | WhirHonestWorkChecked.Counted r parse fuel p route (Q + cap) t u}) ≤
      estimate (Q + cap) t :=
  (WhirHonestWorkChecked.ranked r parse fuel p route Q _ t le_rfl hi).trans
    (combine _ r.n t (if r.pow18 then 18 else 17) size (by unfold cap; omega) hi
      (by split <;> decide))

theorem bounded (size : r.n ≤ 2^22) (Q : ℕ) (hi : Q + cap ≤ 2^128 + 2^120) :
    law (forged r parse fuel p route Q) ≤ estimate (Q + cap) (Q + cap) :=
  (sound r parse fuel p route Q _ le_rfl hi).trans
    (combine _ r.n _ (if r.pow18 then 18 else 17) size (by unfold cap; omega) hi (by split <;> decide))

theorem work (size : r.n ≤ 2^22) (Q : ℕ) (lo : 2^45 ≤ Q) :
    law (forged r parse fuel p route Q) ≤ (Q : ENNReal) / 2^128 := by
  by_cases hi : Q ≤ 2^128
  · have room : Q + cap ≤ 2^128 + 2^120 := Nat.add_le_add hi (by decide)
    exact (bounded r parse fuel p route size Q room).trans (middle Q lo)
  refine MeasureTheory.prob_le_one.trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
  exact_mod_cast ((Nat.lt_of_not_ge hi).le)

theorem original (size : r.n ≤ 2^22) :
    law (WhirHonestParentChecked.forged r parse fuel p route) ≤ 1 / 2^84 :=
  (bounded r parse fuel p route size (2^42) (by decide)).trans originalEstimate

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkRange
