module
public import FormalProof4FHE.TFHE.PBSAngleCountTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

variable {A : Poly → Prop} {c : ℝ} (ha : Test A c) (hc : ∀ v, Common (refTrial s t r v i) q)

def hits (A : Poly → Prop) (n : ℕ) :=
  𝔼 u, 𝔼 R, flag (A (diffMask (p u) q R n))

include ha hc

theorem point :
    flag (A (diffMask P q R (k.val+1))) ≤
      flag (apart P q k A R) + flag (Coincide.periodic P R) +
      flag (A (diffMask P q R k.val) ∧ matchAt s t r i q R k u) := by
  rw [add_assoc]
  apply le_trans (flag_union (q := apart P q k A R)
    (r := A (diffMask P q R (k.val+1)) ∧ ¬apart P q k A R)
    (fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩))
  apply add_le_add le_rfl
  apply flag_union
  rintro ⟨h,hn⟩
  refine or_iff_not_imp_left.mpr fun hp => ?_
  have hd := back ha P q k R (hc u) h hn
  exact ⟨hd.1,hd.2,hp⟩

/-- Charge the last distinct row at its own position. Persistence
across a common row uses 1/2048 of the preceding mass. -/
theorem recur :
    hits s t r i q A (k.val+1) ≤ c + 1/2^8169 + hits s t r i q A k.val / 2048 := by
  have he := add_le_add
    (add_le_add (Finset.expect_le Finset.univ_nonempty fun v _ => separated ha (p v) q k)
      (Finset.expect_le Finset.univ_nonempty fun v _ => Coincide.periodic_bound (p v)))
    (Finset.expect_le_expect (s := Finset.univ) fun R _ =>
      thin s t r i q R k (fun x => A (x false - q.state R k.val false)))
  rw [← Finset.expect_div,Finset.expect_comm (f := fun R v =>
    flag (A ((p v).state R k.val false - q.state R k.val false))),
    Finset.expect_comm (f := fun R v => flag
      (A ((p v).state R k.val false - q.state R k.val false) ∧ matchAt s t r i q R k v))] at he
  simp only [← Finset.expect_add_distrib] at he
  refine le_trans ?_ he
  refine Finset.expect_le_expect fun v _ => Finset.expect_le_expect fun R _ => ?_
  exact point s t r i q R k v ha hc

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
