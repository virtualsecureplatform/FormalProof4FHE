module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkEarly

@[expose] public section
/-! Apply the uniform verifier count to the same single-submission experiment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkLow
open InputIndexedOracle MeasureTheory
open WhirHonestWorkScale (estimate fits)
open WhirHonestWorkChecked (forged)
open WhirHonestStreamPrice (cap)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open OracleProgram (Program)
noncomputable section

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request)
    {X : Type} (p : Program X) (route : X → Request)

theorem bound (size : r.n ≤ 2^22) (Q : ℕ) (hi : Q ≤ 2^45) :
    law (forged r parse 9 p route Q) ≤ estimate (Q + cap) (Q + 71) := by
  refine (measure_mono ?_).trans (WhirHonestWorkRange.ranked r parse 9 p route size Q _
    (by unfold cap; omega))
  intro u h
  exact ⟨h,WhirHonestWorkVerifier.counted r parse 9 p route u Q _ _ h.1 h.2.1
    (WhirHonestWorkLimit.limited u r parse 9 _)⟩

theorem tiny (size : r.n ≤ 2^22) (Q : ℕ) (lo : 1 ≤ Q) (hi : Q ≤ 71) :
    law (forged r parse 9 p route Q) ≤ estimate (Q + cap) (Q + 5) := by
  refine (measure_mono ?_).trans (WhirHonestWorkRange.ranked r parse 9 p route size Q _
    (by unfold cap; omega))
  intro u h
  exact ⟨h,WhirHonestWorkEarly.counted r parse 9 p route u Q _ h.1 h.2.1 lo hi⟩

theorem work (size : r.n ≤ 2^22) (Q : ℕ) (lo : 1 ≤ Q) :
    law (forged r parse 9 p route Q) ≤ (Q : ENNReal) / 2^128 := by
  by_cases short : Q ≤ 71
  · refine (tiny r parse p route size Q lo short).trans (fits _ _ _ ?_)
    have h := Nat.mul_le_mul (Nat.add_le_add_right short cap) (Nat.add_le_add_right short cap)
    unfold cap at *
    linarith only [h,lo]
  have lo : 72 ≤ Q := by omega
  rcases le_total Q (2^45) with hi|hi
  · refine (bound r parse p route size Q hi).trans (fits _ _ _ ?_)
    have h := Nat.mul_le_mul (Nat.add_le_add_right hi cap) (Nat.add_le_add_right hi cap)
    unfold cap at *
    linarith only [h,lo]
  · exact WhirHonestWorkRange.work r parse 9 p route size Q hi

theorem original (size : r.n ≤ 2^22) :
    law (WhirHonestParentChecked.forged r parse 9 p route) ≤ 1 / 2^88 := by
  refine (bound r parse p route size (2^42) (by decide)).trans
    ((fits _ _ (2^40) (by decide +kernel)).trans (le_of_eq ?_))
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkLow
