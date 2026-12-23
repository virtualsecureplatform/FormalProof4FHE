module
public import FormalProof4FHE.TFHE.PBSLogLimitTape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LogLimit
open Triple.Dormant Transcript
variable {n : ℕ} (s : Setup stock) (x : Errors stock)
  (R : Log n ColumnLaw.Cell → Fin n → Cipher)

theorem unseen (h : Prior R) {δ : ℝ} (hδ : 0 ≤ δ) :
    (𝔼 z, flag (ColumnLaw.covered s x (R (Transcript.fresh R (ColumnLaw.observe s x) z))
          (Transcript.fresh R (ColumnLaw.observe s x) z) δ ∧
      ¬reachable s x R (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      630*(4096^n*δ) := by
  let P := fun y => ColumnLaw.covered s x (R y) y δ ∧ ¬reachable s x R y
  have hp := ColumnLaw.compare s x R P h hδ (fun y hy => hy.1)
  have ht (W) : ¬ P (ColumnLaw.rotation s x R W) := fun h => h.2 ⟨W,rfl⟩
  simp only [flag_false (ht _),Fintype.expect_const,zero_add] at hp
  exact hp

theorem small (h : Prior R) (hn : 8020 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (𝔼 z, flag (ColumnLaw.covered s x (R (Transcript.fresh R (ColumnLaw.observe s x) z))
          (Transcript.fresh R (ColumnLaw.observe s x) z) δ)) ≤
      1/2^1380 + 630*(4096^n*δ) := by
  refine le_trans ?_ (add_le_add (overlap s x R h hn) (unseen s x R h hδ))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => flag_union fun hc => ?_
  exact or_iff_not_imp_left.mpr fun hh => ⟨hc,hh⟩
end Circuit.LogLimit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
