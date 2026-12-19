module
public import FormalProof4FHE.TFHE.PBSRadiusScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem branching55 (os : List Op) (h : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79 + 85/2^50) := by
  refine (joint bits rows t (by decide) (by decide) rate55 os h hn).trans ?_
  norm_num

theorem eleven (os : List Op) (h : Slide.check n os) (hn : os.length ≤ 11) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ 1/2^40 := by
  have hl : (os.length:ℝ) ≤ 11 := by exact_mod_cast hn
  exact (branching55 bits rows t os h (by omega)).trans (by linarith)

theorem used42 (os : List Op) (h : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^42) := by
  cases os with
  | nil => simp [missed]
  | cons o os =>
    have hl : (1:ℝ) ≤ (o::os).length := by simp
    exact (branching55 bits rows t _ h hn).trans (by linarith)

theorem self55 (b : Fin 1 → Bool) (k : ℕ) (h : k ≤ 847) :
    (stockLaw rows 1).real {v | missed b t 55 v (chain k)} ≤ k * (1/2^42) := by
  simpa only [chain,List.length_replicate] using used42 b rows t _
    (Slide.linked_check 0 _ (Fiber.self_linked k)) (by simpa [chain] using h)

theorem arbitrary55 (os : List Op) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      price n 84 os + (stockLaw rows (n+1)).real (Set.ofPred (remainder bits t 55 os)) :=
  arbitrary bits rows t (by decide) (by decide) rate55 os

theorem cone55 (os : List Op) (h : Radius.accepts n os) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^40) := by
  cases os with
  | nil => simp [missed]
  | cons o os =>
    have hl : (1:ℝ) ≤ (o::os).length := by simp
    have hc : (total n (o::os):ℝ) ≤ ((o::os).length:ℝ)*847 := by exact_mod_cast cost_le n (o::os)
    refine (certified bits rows t (by decide) (by decide) rate55 _ h).trans ?_
    rw [price,Nat.cast_ofNat]
    linarith

theorem single_budget (os : List Op) (h : Radius.accepts n os)
    (hn : total n os + os.length * 84 ≤ 959) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ 1/2^40 := by
  have hl : ((total n os:ℝ) + (os.length:ℝ)*84) ≤ 959 := by exact_mod_cast hn
  refine (certified bits rows t (by decide) (by decide) rate55 _ h).trans ?_
  rw [price,Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) (total n os)]

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
