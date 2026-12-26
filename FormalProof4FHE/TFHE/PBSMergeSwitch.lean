module
public import FormalProof4FHE.TFHE.PBSMergeTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
theorem spread (s : Setup stock) (ct : Cipher) (h : active ct) (r : RowWords)
    (f : Vector → ℝ) :
    (𝔼 W, f (mask s (keyErrors r) ct W)) = 𝔼 v, f v := by
  let d := direction ⟨[],ct⟩
  have hd : coeff ct d = 1 :=
    (direction_exists ⟨[],ct⟩).choose_spec.2 (available ct h)
  have he (v : Vector) :
      (𝔼 W, f (mask s (keyErrors r) ct W + v)) =
        𝔼 W, f (mask s (keyErrors r) ct W) := by
    apply Fintype.expect_equiv (Equiv.addRight (move d v))
    exact fun W => congrArg f (mask_move s _ _ W _ v hd).symm
  have ht (W : SwitchMasks) :
      (𝔼 v, f (mask s (keyErrors r) ct W + v)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (mask s (keyErrors r) ct W)) _ _ (fun _ => rfl)
  have hc := Finset.expect_comm Finset.univ Finset.univ
    (fun v W => f (mask s (keyErrors r) ct W + v))
  simpa only [he,ht,Fintype.expect_const] using hc

variable (rows : RowLaws stock) (t : Twiddles) (k : Secret) (R : RingTape)
  (ct : Cipher) (d : ℕ)
local notation "S" => withRing (secret k) R

def warning (p : Point) :=
  active ct ∧ Address.alert d (Address.signal S ct p.1 p.2
    (fields (mask S (keyErrors p.2) ct p.1)))

include t in
theorem charge (r : RowWords) :
    (dist rows).real {p | warning k R ct d (p.1,blend r p.2)} ≤ Address.price d k := by
  refine le_trans ?_ (test rows t k R ct d)
  refine compare_draw (rowDist rows) _ _ fun u => ?_
  by_cases h : active ct
  · let f := fun v => flag (switched k R ct d (fields v) u)
    refine le_trans (b := 𝔼 W, f (mask S (keyErrors (blend r u)) ct W)) ?_ ?_
    · exact Finset.expect_le_expect fun W _ => monoFlag fun a =>
        needed t k R ct d W _ r u a.2
    rw [spread _ _ h,reduce_mean (fun v => flag (switched k R ct d v u))]
  simp only [warning,h,false_and,flag_false not_false,Fintype.expect_const]
  exact Finset.expect_nonneg fun _ _ => flag_nonneg _
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
