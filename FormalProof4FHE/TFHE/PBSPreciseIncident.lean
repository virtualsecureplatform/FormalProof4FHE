module
public import FormalProof4FHE.TFHE.PBSPreciseGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Mirror (accepted compatible)
open Branch (atGate)
variable {n p u : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (d : ℕ) (os : List Op) (o : Op)
theorem incident (hp : 42 ≤ p) (hc : compatible p u) :
    (stockLaw rows (n+1)).real
      {v | ActiveKey (secret v.1) ∧ atGate bits t d (accepted p) os o v} ≤ total u d := by
  let f := Shared.Circuit.source bits
  let m := ordered o
  let A := fun i => fun (k : Secret) (u : Inputs (n+1)) => tree (Circuit.inputs bits k u) os i
  let μ := (inputLaw rows (n+1)).prod (law rows)
  let F := fun k v => ActiveKey (secret k) ∧ atGate bits t d (accepted p) os o (k,v)
  change ((uniform Secret).prod μ).real {w | F w.1 w.2} ≤ _
  rw [Coupled.mean_left]
  refine le_trans ?_ (mean d u)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : ¬ ActiveKey (secret k)
  · have he : Set.ofPred (F k) = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => h hu.1
    rw [he,measureReal_empty]
    exact price_nonneg k d u
  apply Gates.average _ _ (price_nonneg k d u)
  intro v
  have ht := gate k t (A m.1 k v) (A m.2 k v) (logic f os m.1) (logic f os m.2)
    (decide (m.1 = m.2)) rows d hp hc (not_not.mp h)
  refine (measureReal_mono ?_ (measure_ne_top (law rows) _)).trans ht
  exact fun _ hw => hw.2

def paidHere (v : Batch (n+1)) :=
  ActiveKey (secret v.1) ∧ atGate bits t d (accepted 42) os o v

theorem covered :
    (stockLaw rows (n+1)).real (Set.ofPred (paidHere bits t d os o)) ≤ total 36 d :=
  incident bits rows t d os o (by decide) Mirror.use42
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
