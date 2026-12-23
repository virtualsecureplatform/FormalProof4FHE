module
public import FormalProof4FHE.TFHE.PBSLogLimitMass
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

theorem dir : Fintype.card Direction = 2^(16*5516) := by
  simp only [Direction,Suffix,Z,Fintype.card_fun,Fintype.card_fin,
    show 65536 = 2^16 by decide,←pow_mul]
  exact congrArg (fun e : ℕ => 2^e) (show
    16 * halfStep stock.ksBits * stock.ksRows * switched stock = 16 * 5516 by decide +kernel)

theorem tape : (Fintype.card SwitchMasks : ℝ) = 2^(16*5516*630) := by
  rw [Fintype.card_congr ColumnLaw.columns,Fintype.card_fun,Nat.cast_pow,
    show Fintype.card RoundIdx = 630 by rw [Fintype.card_fin];rfl,
    dir,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]

theorem capacity_bound (hn : 8020 ≤ n) :
    (Fintype.card SwitchMasks:ℝ) * (1/2^6933)^n ≤ 1/2^1380 := by
  rw [tape,div_pow,one_pow,←pow_mul,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The upper bound on comparison runs reachable with any shared
switch tape applies before testing correctness. -/
def reachable (y : Log n ColumnLaw.Cell) := ∃ W, ColumnLaw.rotation s x R W = y

theorem overlap (h : Prior R) (hn : 8020 ≤ n) :
    (𝔼 z, flag (reachable s x R (Transcript.fresh R (ColumnLaw.observe s x) z))) ≤
      1/2^1380 := by
  let F := Transcript.fresh R (ColumnLaw.observe s x)
  let W := ColumnLaw.rotation s x R
  refine le_trans (b := 𝔼 z, ∑ w, flag (F z = W w)) ?_ ?_
  · refine Finset.expect_le_expect fun z _ => le_trans (monoFlag ?_) (Double.union_flags _)
    rintro ⟨w,hh⟩
    exact ⟨w,hh.symm⟩
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun w _ => point s x R h (W w)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact capacity_bound hn
end Circuit.LogLimit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
