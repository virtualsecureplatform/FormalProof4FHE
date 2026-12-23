module
public import FormalProof4FHE.TFHE.PBSMergeSwitch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
    (k : Secret) (R : RingTape) (d : ℕ)

def follow (r : RowWords) : Cipher :=
  let c := result t (k,R,0,r) z
  Native.combine .nand c c

theorem supported (r u : RowWords) :
    follow t z k R (blend r u) = follow t z k R r := by
  have he : result t (k,R,0,blend r u) z = result t (k,R,0,r) z :=
    candidate_blend (secret k) t R r u (.gate (.leaf 0) (.leaf 0)) (representative z.2) z.1
  simp only [follow,he]

theorem unroll : MeasurePreserving
    (fun p : RowWords × Point => (p.2.1,blend p.1 p.2.2))
    ((rowDist rows).prod (dist rows)) (dist rows) := by
  let ν := rowDist rows
  let μ := uniform SwitchMasks
  have h₁ := (measurePreserving_prodAssoc ν μ ν).symm
  have hs : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have h₂ := hs.prod (MeasurePreserving.id ν)
  have h₃ := measurePreserving_prodAssoc μ ν ν
  have h₄ := (MeasurePreserving.id μ).prod (blend_law rows)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def raised (a : Key) :=
  warning a.1 a.2.1 (follow t z a.1 a.2.1 a.2.2.2) d a.2.2

theorem address :
    (keys rows).real (Set.ofPred (raised t z d)) ≤ Address.bill d := by
  rw [keys,Coupled.mean_left (History.law rows) (fun k w => raised t z d (k,w))]
  refine le_trans ?_ (Address.average d)
  refine Finset.expect_le_expect fun k _ => ?_
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro R
  rw [← (unroll rows).hasLaw.measureReal_eq
    (p := fun p => raised t z d (k,R,p)) ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (Address.price_nonneg _ _)
  intro r
  simp only [raised,supported]
  exact charge rows t k R (follow t z k R r) d r
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
