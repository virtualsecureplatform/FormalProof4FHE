module
public import FormalProof4FHE.TFHE.PBSQuarterTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

variable (A : (Fin n → Cipher) → Finset (Tuple n))
set_option exponentiation.threshold 18000

theorem absorb (h : Prior R) (hn : n ≤ 5517) (hg : ∀ y, P y → good (R y)) :
    -signed s x R P (remainder paid) ≤
      (𝔼 z, flag (good (R (Transcript.fresh R (ColumnLaw.observe s x) z)) ∧
        heavy (R (Transcript.fresh R (ColumnLaw.observe s x) z)))) + 1/2^45 := by
  let Q := fun y => P y ∧ ¬heavy (R y)
  let Y := Transcript.fresh R (ColumnLaw.observe s x)
  have hh := identity s x R P paid h subset
  have hc := neglect s x R Q h hn (fun y hy => hg y hy.1) (fun _ hy => hy.2)
  have hr : (𝔼 W, flag (Q (ColumnLaw.rotation s x R W))) ≤
      (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) :=
    Finset.expect_le_expect fun _ _ => monoFlag fun h => h.1
  have hs : (𝔼 z, flag (P (Y z))) ≤ (𝔼 z, flag (Q (Y z))) +
      (𝔼 z, flag (good (R (Y z)) ∧ heavy (R (Y z)))) := by
    rw [←Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun z _ => flag_union fun hp => ?_
    exact or_iff_not_imp_right.mpr fun he => ⟨hp,fun hh => he ⟨hg _ hp,hh⟩⟩
  unfold Y at hs
  linarith only [hh,hc,hs,hr,(le_abs_self _).trans (bound s x R P h hn hg)]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
