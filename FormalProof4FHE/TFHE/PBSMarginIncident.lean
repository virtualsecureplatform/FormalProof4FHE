module
public import FormalProof4FHE.TFHE.PBSMarginGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Mirror (accepted compatible)
open Branch (atGate)
variable {d : ℕ} {c : ℝ} (L : Limit d c) {n p u : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (os : List Op) (o : Op)
include L

theorem incident (hp : 42 ≤ p) (hc : compatible p u) :
    (stockLaw rows (n+1)).real
      {v | ¬Spectral.exception v ∧ ActiveKey (secret v.1) ∧ atGate bits t d (accepted p) os o v} ≤ 2^23 * Address.bill u + c := by
  let f := Shared.Circuit.source bits
  let m := ordered o
  let A := fun i => fun (k : Secret) (u : Inputs (n+1)) => tree (Circuit.inputs bits k u) os i
  let μ := (inputLaw rows (n+1)).prod (law rows)
  let F := fun k v => ¬Spectral.exception (k,v) ∧ ActiveKey (secret k) ∧ atGate bits t d (accepted p) os o (k,v)
  change ((uniform Secret).prod μ).real {w | F w.1 w.2} ≤ _
  rw [Coupled.mean_left]
  refine le_trans ?_ (average L u)
  refine Finset.expect_le_expect fun k _ => ?_
  by_cases h : ¬ ActiveKey (secret k)
  · have he : Set.ofPred (F k) = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => h hu.2.1
    rw [he,measureReal_empty]
    exact key_nonneg L k u
  apply Gates.average _ _ (key_nonneg L k u)
  intro v
  have ht := gate L k t (A m.1 k v) (A m.2 k v) (logic f os m.1) (logic f os m.2)
    (decide (m.1 = m.2)) rows hp hc (not_not.mp h)
  refine (measureReal_mono ?_ (measure_ne_top (law rows) _)).trans ht
  exact fun _ hw => ⟨hw.1,hw.2.2⟩

theorem covered :
    (stockLaw rows (n+1)).real {v | ¬Spectral.exception v ∧ Precise.paidHere bits t d os o v} ≤
      1/2^66 + c :=
  (incident L bits rows t os o (by decide) Mirror.use42).trans (add_le_add Mirror.address42 le_rfl)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
