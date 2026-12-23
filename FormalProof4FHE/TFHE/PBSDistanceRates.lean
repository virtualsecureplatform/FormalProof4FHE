module
public import FormalProof4FHE.TFHE.PBSDistanceTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Distance
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

theorem base550 (hl : Fiber.linked os) (hn : os.length ≤ 5517) :
    risk rows bits t os 550 ≤ 1/2^5516 + os.length * (1/2^296) :=
  bound rows bits t 550 2098 296 os hl
    (fun j => (Sparse.short j (by simpa)).trans
      (Nat.pow_le_pow_right (by decide) (by decide))) (by decide)

theorem base470 (hl : Fiber.linked os) (hn : os.length ≤ 8019) :
    risk rows bits t os 470 ≤ 1/2^5516 + os.length * (1/2^296) :=
  bound rows bits t 470 2098 296 os hl
    (fun j => (Sparse.medium j (by simpa)).trans
      (Nat.pow_le_pow_right (by decide) (by decide))) (by decide)

theorem base72 (hl : Fiber.linked os) (hn : os.length ≤ 2^40) :
    risk rows bits t os 72 ≤ 1/2^5516 + os.length * (1/2^313) :=
  bound rows bits t 72 2064 313 os hl (fun j => Sparse.long j (by simpa)) (by decide)

def cutoff (g : ℕ) := if g ≤ 5517 then 922 else if g ≤ 8019 then 749 else 104

theorem count {n : ℕ} (i : Fin n) (hn : n ≤ 2^40) :
    (Sparse.earlier i (cutoff n)).card ≤ 2^3590 := by
  unfold cutoff
  split
  · exact short i ‹_›
  split
  · exact medium i ‹_›
  exact long i hn

theorem prices (hl : Fiber.linked os) (hn : os.length ≤ 2^40) :
    risk rows bits t os (cutoff os.length) ≤ 1/2^5516 + os.length * (1/2^44) := by
  refine bound rows bits t _ 2602 44 os hl ?_ (by decide)
  intro i
  have h := count i (by simpa)
  rw [show cutoff os.reverse.length = cutoff os.length by simp] at h
  exact h
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
