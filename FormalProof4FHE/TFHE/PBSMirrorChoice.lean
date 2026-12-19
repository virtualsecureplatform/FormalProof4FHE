module
public import FormalProof4FHE.TFHE.PBSMirrorFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
variable (k : Secret) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (reuse : Bool)
local notation "s" => secret k
local notation "S" => withRing (secret k) R
local notation "B" => second reuse a b

variable (rows : RowLaws stock) (e : ℕ)

def selected (u : LowFields) (p : Vector × Vector) :=
  ∃ z, trialPair k R (possibilities s t R r a b reuse p z) r e u

theorem choices (p : Vector × Vector) (u : LowFields) :
    (rowDist rows).real {q | selected k t R q a b reuse e u p} ≤
      2^22 * budget k e u := by
  rw [← (blend_law rows).hasLaw.measureReal_eq
    (p := fun q => selected k t R q a b reuse e u p)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (mul_nonneg (by positivity) (budget_nonneg _ _ _))
  intro x
  let A := fun z : PairIndex =>
    {q | trialPair k R (possibilities s t R x a b reuse p z) (blend x q) e u}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le A).trans
      ((Finset.sum_le_sum (fun z _ => row_bound rows t k R
        (possibilities s t R x a b reuse p z) x e u)).trans ?_))
  · rintro q ⟨z,hz⟩
    refine Set.mem_iUnion.mpr ⟨z,?_⟩
    simp only [possibilities,candidate_blend] at hz
    exact hz
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem given_rows {d : ℕ} (h : compatible d e) :
    (𝔼 W, flag (raised k t R r a b reuse d W)) ≤
      𝔼 p : LowFields × Vector × Vector, flag (selected k t R r a b reuse e p.1 p.2) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  refine (spread k t R r a b reuse h).trans (Finset.expect_le_expect fun v _ => ?_)
  exact FourStep.draw s t R r a b reuse (fun ct => trialPair k R ct r e v)

theorem conditional {d : ℕ} (h : compatible d e) :
    (dist rows).real {w | raised k t R w.2 a b reuse d w.1} ≤
      2^23 * Address.price e k := by
  let g := fun w : (LowFields × Vector × Vector) × RowWords =>
    selected k t R w.2 a b reuse e w.1.1 w.1.2
  refine (compare_draw (rowDist rows) (fun w : Point => raised k t R w.2 a b reuse d w.1) g ?_).trans ?_
  · intro q
    exact given_rows k t R q a b reuse e h
  unfold g
  rw [Coupled.mean_left (rowDist rows)
    (fun (p : LowFields × Vector × Vector) q => selected k t R q a b reuse e p.1 p.2),← Finset.univ_product_univ,
    Finset.expect_product]
  refine (Finset.expect_le_expect (fun u _ => Finset.expect_le Finset.univ_nonempty
    (fun p _ => choices k t R a b reuse rows e p u))).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (average k e) (by positivity : (0:ℝ) ≤ 2^22)).trans_eq ?_
  ring
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
