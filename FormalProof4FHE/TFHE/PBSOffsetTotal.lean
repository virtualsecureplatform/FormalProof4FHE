module
public import FormalProof4FHE.TFHE.PBSOffsetFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Offset
open Triple.Dormant Transcript ColumnLaw
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

def cut (j : ℕ) := Finset.univ.filter (fun l : RoundIdx => l.val < j)

theorem zero_cut : cut 0 = ∅ := by ext; simp [cut]
theorem end_cut : cut 630 = Finset.univ := by
  ext j
  simp [cut]
  exact j.isLt

theorem advance : cut (i.val+1) = insert i (cut i.val) := by
  ext j
  simp only [cut,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,Fin.ext_iff]
  omega

def effect := 𝔼 U, 𝔼 V, localSum s x i R (cut i.val) U V P

def level (j : ℕ) := 𝔼 U, 𝔼 V, flag (P (mixed s x R (cut j) U V))

theorem decrement (h : Prior R) :
    effect s x i R P = level s x R P i.val - level s x R P (i.val+1) := by
  have hi : i ∉ cut i.val := by simp [cut]
  unfold effect level
  rw [advance]
  exact (average i (fun U V => flag (P (mixed s x R (cut i.val) U V)))
    (fun U V => flag (P (mixed s x R (insert i (cut i.val)) U V))) _
    fun U V => events s x i R (cut i.val) U V P h hi).symm

theorem telescope (a : ℕ → ℝ) :
    (∑ i : RoundIdx, (a i.val - a (i.val+1))) = a 0 - a 630 := by
  rw [←neg_neg (∑ i : RoundIdx, _),← Finset.sum_neg_distrib]
  simp only [neg_sub]
  rw [Fin.sum_univ_eq_sum_range (fun i => a (i+1) - a i),Finset.sum_range_sub,neg_sub]
  rfl

/-- Exact for every test, irrespective of linear dependencies among
the requests, with no comparison loss per record. -/
theorem identity (h : Prior R) :
    (𝔼 W, flag (P (ColumnLaw.rotation s x R W))) -
      (𝔼 z, flag (P (Transcript.fresh R (observe s x) z))) =
    ∑ i, effect s x i R P := by
  simp only [decrement s x _ R P h,telescope (level s x R P)]
  unfold level
  simp only [zero_cut,end_cut,full,ColumnLaw.zero,Fintype.expect_const]
  rw [← Fintype.expect_equiv transpose
    (fun z => flag (P (Transcript.fresh R (observe s x) (transpose z)))) _ (fun _ => rfl)]
  rw [← Fintype.expect_equiv columns.symm
    (fun U => flag (P (ColumnLaw.rotation s x R (columns.symm U)))) _ (fun _ => rfl)]
end Circuit.Offset
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
