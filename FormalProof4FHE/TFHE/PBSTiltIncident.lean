module
public import FormalProof4FHE.TFHE.PBSTiltPremium
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit Branch
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
  (d : ℕ) (os : List Op) (o : Op)

theorem incident (P : Incident) {z : ℝ} (hz : 0 ≤ z)
    (hp : ∀ s a b i j reuse, FitsKey joint s → ActiveKey s →
      (law rows).real (Set.ofPred (P s t a b i j reuse d)) ≤ cost d s z) :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ atGate bits t d P os o v} ≤ bill d z := by
  let f := Shared.Circuit.source bits
  let m := ordered o
  let A := fun i => fun (k : Secret) (u : Inputs (n+1)) => tree (Circuit.inputs bits k u) os i
  let μ := (inputLaw rows (n+1)).prod (law rows)
  let F := fun k u => ¬exceptional k ∧ atGate bits t d P os o (k,u)
  change ((uniform Secret).prod μ).real {w | F w.1 w.2} ≤ _
  rw [Coupled.mean_left]
  refine le_trans ?_ (mean_cost d z)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : exceptional k
  · have he : Set.ofPred (F k) = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => hu.1 h
    rw [he,measureReal_empty]
    exact cost_nonneg _ _ hz
  apply Gates.average _ _ (cost_nonneg _ _ hz)
  intro u
  have ht := hp (secret k) (A m.1 k u) (A m.2 k u) (logic f os m.1) (logic f os m.2)
    (decide (m.1 = m.2)) (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2)
  refine (measureReal_mono ?_ (measure_ne_top (law rows) _)).trans ht
  exact fun _ hw => hw.2

theorem risk :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ atGate bits t d measured os o v} ≤
      bill d (48/2^50) :=
  incident bits rows t d os o measured (by norm_num) fun s a b i j reuse _ =>
    Tilt.measured_bound d s t a b i j rows reuse

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
