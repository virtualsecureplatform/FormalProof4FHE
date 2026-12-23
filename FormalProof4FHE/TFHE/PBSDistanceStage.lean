module
public import FormalProof4FHE.TFHE.PBSDistanceFirst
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

def front (bs : List Op) : Op := bs.headD (0,0)

theorem separate (a : Hybrid.Base n) (bs : List Op) (u : Fin bs.length → Vector)
    (hs : small (issued t a.1 (Hybrid.input bits a) bs u) b) :
    inactive bits (front bs) a ∨ later (issued t a.1 (Hybrid.input bits a) bs u) b := by
  refine or_iff_not_imp_left.mpr fun hi => Sparse.separate b hs ?_
  intro j hj
  cases bs with
  | nil => exact Fin.elim0 j
  | cons o bs =>
    rw [show j = 0 from Fin.ext hj,Sparse.head]
    exact not_not.mp hi

theorem stage (hl : Fiber.linked os)
    (hc : ∀ j : Fin os.reverse.length, (Sparse.earlier j b).card ≤ 2^Pair.room m) (a : Hybrid.Base n) :
    (𝔼 u, flag (small (issued t a.1 (Hybrid.input bits a) os.reverse u) b)) ≤
      flag (inactive bits (front os.reverse) a) +
        os.length * Sparse.rate (secret a.1.1) t a.1.2.2 a.1.2.1 m := by
  have hs := Sparse.run t a.1 (Hybrid.input bits a) os.reverse b m (by simpa) hc
  refine le_trans (b := 𝔼 u, (flag (inactive bits (front os.reverse) a) +
    flag (later (issued t a.1 (Hybrid.input bits a) os.reverse u) b))) ?_ ?_
  · exact Finset.expect_le_expect fun u _ => flag_union (separate bits t b a os.reverse u)
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  refine add_le_add le_rfl (hs.trans_eq ?_)
  rw [List.length_reverse]

theorem bound (hl : Fiber.linked os)
    (hc : ∀ j : Fin os.reverse.length, (Sparse.earlier j b).card ≤ 2^Pair.room m)
    (he : m+2*h ≤ 2690) :
    risk rows bits t os b ≤ 1/2^5516 + os.length * (1/2^h) := by
  refine (Hybrid.mean_le rows (stage bits t b m os hl hc)).trans ?_
  rw [Hybrid.mean_add,Hybrid.mean_mul]
  exact add_le_add (first rows bits t _)
    (mul_le_mul_of_nonneg_left (Sparse.mean_rate (n:=n) rows t m h he) (by positivity))
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
