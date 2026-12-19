module
public import FormalProof4FHE.TFHE.PBSTransportAngles
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable (t : Twiddles) (i j : Bool) (d : ℕ) (rows : RowLaws stock)
  (n : ℕ) (u : Vector)

theorem fixed (k : Secret) (ha : ActiveKey (secret k)) :
    (law rows).real {w | Coupled.possible (secret k) t w.1 w.2.2 i j u d} ≤ Dense.cost d k := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => Coupled.possible (secret k) t R p.2 i j u d)]
  refine le_trans ?_ (Dense.possible_bound d (secret k) t i j rows ha u)
  refine Finset.expect_le_expect fun R _ => ?_
  have hs : HasLaw Prod.snd (rowDist rows) (dist rows) := measurePreserving_snd.hasLaw
  exact (hs.measureReal_eq (p := fun r => Coupled.possible (secret k) t R r i j u d)
    ((Set.to_countable _).measurableSet)).le

theorem fixed_secret (k : Secret) :
    ((inputLaw rows n).prod (law rows)).real {w | adverse t i j d (k,w) u} ≤ Dense.cost d k := by
  by_cases hk : exceptional k
  · simpa only [adverse,hk,not_true,false_and,Set.ofPred_false,measureReal_empty] using
      (Dense.positive_cost d k)
  apply Gates.average _ _ (Dense.positive_cost _ _)
  intro x
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (fixed t i j d rows u k (not_not.mp (not_or.mp hk).2))
  exact fun w h => h.2

theorem reference :
    (stockLaw rows n).real {w | adverse t i j d w u} ≤ Dense.bill d := by
  rw [stockLaw,Coupled.mean_left _ (fun k w => adverse t i j d (k,w) u)]
  exact (Finset.expect_le_expect fun k _ => fixed_secret t i j d rows n u k).trans (Dense.average d)

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
