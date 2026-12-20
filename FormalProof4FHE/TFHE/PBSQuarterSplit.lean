module
public import FormalProof4FHE.TFHE.PBSQuarterRecords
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

def remainder (cs : Fin n → Cipher) := (Harmonic.residual (requests cs)).filter fun k => k ∉ A cs

theorem split (hA : ∀ cs, A cs ⊆ Harmonic.residual (requests cs)) :
    Offset.localSum s x i R S U V P =
      (amount s x i R S U V P A).re +
        (amount s x i R S U V P (remainder A)).re := by
  suffices (Offset.localSum s x i R S U V P : ℂ) =
      amount s x i R S U V P A + amount s x i R S U V P (remainder A) by
    exact congrArg Complex.re this
  rw [Harmonic.local_exact,amount,amount,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hh := Finset.sum_filter_add_sum_filter_not (Harmonic.residual (requests (R y)))
    (fun k => k ∈ A (R y)) (fun k => part s x i R S U V k y)
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hA _)] at hh
  exact hh.symm

def column := 𝔼 U, 𝔼 V, (amount s x i R (Offset.cut i.val) U V P A).re

def signed := ∑ i, column s x i R P A

theorem identity (h : Prior R) (hA : ∀ cs, A cs ⊆ Harmonic.residual (requests cs)) :
    (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) -
      (𝔼 z, flag (P (Transcript.fresh R (ColumnLaw.observe s x) z))) =
    signed s x R P A + signed s x R P (remainder A) := by
  rw [Offset.identity s x R P h,signed,signed,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Offset.effect,split s x j R _ _ _ P A hA,Finset.expect_add_distrib,column]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
