module
public import FormalProof4FHE.TFHE.PBSMosaicRewind
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000
open Merge (representative Frame)
open Basin (Bins)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (i j : Fin 2048)

abbrev Stamp := Query × Vector

/-- The switch request together with the copied prefix before adding any
switch rows. Doubling lets the comparison also cover a two-row determinant of two. -/
def stamp (v : Vector) (R : RingTape) : Stamp :=
  let x := Double.result s t r v i R
  (2 * coeff x, 2 * base s r R x)

def fits (m : ℤ) (z : Stamp) := z.1 = 0 ∧ around m z.2
def put (x : Vector) : Stamp := (0,x)

theorem compare (u v a b : Vector) :
    (𝔼 R, flag (fits 4351 (stamp s t r i u R + put a - (stamp s t r j v R + put b)))) ≤
      (𝔼 R, flag (identical (refTrial s t r u i) (refTrial s t r v j) R stock.n)) +
        1/2^6946 := by
  let p := refTrial s t r u i
  let q := refTrial s t r v j
  refine le_trans ?_ (add_le_add le_rfl (arrives_bound p q (center (b-a))))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun R _ => flag_union fun h =>
    or_iff_not_imp_right.mpr fun hn =>
      backwards p q _ (common_ref _ _ _ _ _ _ _) R hn _ le_rfl ?_
  obtain ⟨hh,ha⟩ := h
  simp only [stamp,put,Prod.fst_sub,Prod.fst_add,add_zero,sub_eq_zero] at hh
  refine infer_region s r R (p.state R stock.n) (q.state R stock.n) _ hh ?_
  simp only [stamp,put,Prod.snd_sub,Prod.snd_add] at ha
  rw [mul_sub,show ∀ x y : Vector, x-y-(b-a) = x+a-(y+b) from fun x y => by abel]
  exact ha
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
