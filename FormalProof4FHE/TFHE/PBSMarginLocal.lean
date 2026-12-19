module
public import FormalProof4FHE.TFHE.PBSMarginJoint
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
open Coupled (fault)
set_option exponentiation.threshold 1024
variable {d n : ℕ} {c : ℝ} (L : Limit d c)
  (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
include L

theorem local_bound (os : List Op) (o : Op) {b : ℝ}
    (hu : (stockLaw rows (n+1)).real {v | ¬FourStep.verified bits t os o v} ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault d bits t os o)) ≤
      1/2^896 + (1/2^630 + (b + (1/2^66+c))) := by
  have hh := (measureReal_union_le _ _).trans
    (add_le_add hu (covered L bits rows t os o))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (Spectral.shared rows (n+1)) ((measureReal_union_le _ _).trans
      (add_le_add (Precise.key_bound rows) hh))))
  intro v hv
  refine or_iff_not_imp_left.mpr fun hg => ?_
  refine or_iff_not_imp_left.mpr fun hk => or_iff_not_imp_left.mpr fun h₀ => ?_
  refine ⟨hg,not_not.mp hk,?_⟩
  let a := ordered o
  let f := Circuit.inputs bits v.1 v.2.1
  have he : second (decide (a.1 = a.2)) (tree f os a.1) (tree f os a.2) = tree f os a.2 :=
    by by_cases hz : a.1 = a.2 <;> simp [second,hz]
  have hs := Coupled.swap_fault d bits t os o v hv
  simp only [fault,Coupled.accurate,eval_tree] at hs
  unfold a f at he
  refine ⟨hs.1,?_,?_,not_not.mp h₀⟩
  · rw [he]
    exact hs.2.1
  rw [he]
  exact hs.2.2

theorem via_shift (os : List Op) (o : Op) {b : ℝ}
    (hu : (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t (o::os))) ≤ b) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault d bits t os o)) ≤
      1/2^896 + (1/2^630 + (b + (1/2^66+c))) :=
  local_bound L bits rows t os o ((measureReal_mono fun v (hv : ¬FourStep.verified bits t os o v) =>
    show Signed.interrupted bits t (o::os) v from Classical.byContradiction fun h => hv (FourStep.cleared bits t os o v h)).trans hu)


end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
