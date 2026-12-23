module
public import FormalProof4FHE.TFHE.PBSHarmonicTree
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock) (i : RoundIdx)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher) (S : Finset RoundIdx)
  (U : ColumnLaw.Columns) (V : ColumnLaw.Draw n)
variable (P : Log n ColumnLaw.Cell → Prop)
open scoped Classical

def cost (k : Tuple n) := ∏ j, rate (k j)
def weight (A : Finset (Tuple n)) := ∑ k ∈ A, cost k

theorem cost_nonneg (k : Tuple n) : 0 ≤ cost k :=
  Finset.prod_nonneg fun _ _ => nonneg _

def part (k : Tuple n) (y : Log n ColumnLaw.Cell) :=
  mode (target s x i (R y) (fun a => ColumnLaw.vector s x S U V a (R y a)) y)
    k (shift s x i (R y))

theorem sum_part (h : Prior R) (k : Tuple n) :
    (∑ y, ‖part s x i R S U V k y‖) ≤ cost k := by
  let C (j : Fin n) (r : Cipher × Vector) (y : ColumnLaw.Cell) :=
    ‖piece (fun a => ColumnLaw.see s x i r a = y) (k j) (mask s x r.1 0 i)‖
  have hc (j : Fin n) (r : Cipher × Vector) : (∑ y, C j r y) ≤ rate (k j) :=
    total (ColumnLaw.see s x i r) (k j) (mask s x r.1 0 i) (consecutive s x i r)
      (SliceCell.count s (Response.lowPhase s x r.1 0) r.2 i)
  simp only [part,mode,norm_prod]
  exact tree (ColumnLaw.info s x R S U V) C (fun a => rate (k a))
    (ColumnLaw.predictable s x R S U V h) (fun _ _ _ => norm_nonneg _)
    (fun _ => nonneg _) hc

theorem local_exact :
    (Offset.localSum s x i R S U V P : ℂ) =
      ∑ y ∈ Finset.univ.filter P, ∑ k ∈ residual (requests (R y)),
        part s x i R S U V k y := by
  simp only [Offset.localSum,Offset.selected,Complex.ofReal_sum,contrast,part]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
