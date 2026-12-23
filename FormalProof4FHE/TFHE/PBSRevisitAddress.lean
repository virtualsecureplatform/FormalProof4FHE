module
public import FormalProof4FHE.TFHE.PBSRevisitCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame)
open Mirror (raised accepted selected)
open Address (LowFields)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame) (k : Secret)
    (n : ℕ) (i : Bool)
local notation "S" => secret k
local notation "A" => root t z k
set_option exponentiation.threshold 8192

/-- The actual operand can depend on both the ring table and its
errors. At a computed root the comparison ciphertext is determined
by its frame and the same key, independently of the subtrees. -/
theorem conditional (R : RingTape) :
    (dist rows).real {w | raised k t R w.2 (A R w.2 (n+1)) (A R w.2 (n+1)) true 55 w.1} ≤
      2^23 * Address.price 45 k := by
  let b : Tree := .gate (.leaf 0) (.leaf 0)
  let g := fun w : (LowFields × Vector × Vector) × RowWords =>
    selected k t R w.2 b b true 45 w.1.1 w.1.2
  refine (compare_draw (rowDist rows)
    (fun w : Point => raised k t R w.2 (A R w.2 (n+1)) (A R w.2 (n+1)) true 55 w.1) g ?_).trans ?_
  · intro q
    have h := Mirror.given_rows k t R q (A R q (n+1)) (A R q (n+1)) true 45 Mirror.use55
    simp only [root_step] at h ⊢
    exact h
  unfold g
  rw [Coupled.mean_left (rowDist rows)
    (fun (p : LowFields × Vector × Vector) q => selected k t R q b b true 45 p.1 p.2),
    ← Finset.univ_product_univ,Finset.expect_product]
  refine (Finset.expect_le_expect (fun u _ => Finset.expect_le Finset.univ_nonempty
    (fun p _ => Mirror.choices k t R b b true rows 45 p u))).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (Mirror.average k 45) (by positivity : (0:ℝ) ≤ 2^22)).trans_eq ?_
  ring

theorem address :
    (law rows).real {w | raised k t w.1 w.2.2 (A w.1 w.2.2 (n+1))
      (A w.1 w.2.2 (n+1)) true 55 w.2.1} ≤ 2^23 * Address.price 45 k := by
  apply Gates.average _ _ (mul_nonneg (by positivity) (Address.price_nonneg _ _))
  exact fun R => conditional rows t z k n R
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
