module
public import FormalProof4FHE.TFHE.PBSCoupledRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open Circuit
set_option exponentiation.threshold 1024
variable {n : ℕ} (d : ℕ) (bits : Fin (n+1) → Bool) (t : Twiddles)

variable (rows : RowLaws stock) {c : ℕ}

theorem split (os : List Op) (o : Op) (v : Batch (n+1)) (hk : ¬ exceptional v.1)
    (h : fault d bits t os o v) :
    Fiber.broke bits t (o::os) v ∨ paidHere d bits t os o v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hi := not_not.mp (show ¬ ¬ History.independent _ from hn)
  rw [Circuit.prior,History.independent] at hi
  exact ⟨hk,h,Fiber.tested_of_pivot _ _ _ _ _ os o hi.2 hi.1⟩

theorem normal (hr : Rate d c) (os : List Op) (o : Op)
    (h : Slide.check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real {v | ¬exceptional v.1 ∧ fault d bits t os o v} ≤
      ((o::os).length + (c:ℝ))/2^50 := by
  have hb := (measureReal_union_le _ _).trans
    (add_le_add (Slide.rank_bound bits rows t _ h hn) (hr bits rows t os o))
  refine (measureReal_mono ?_).trans (hb.trans (le_of_eq (by ring)))
  exact fun v h => split d bits t os o v h.1 h.2

theorem local_bound_of_rate (hr : Rate d c) (os : List Op) (o : Op)
    (h : Slide.check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault d bits t os o)) ≤
      1/2^44 + 1/2^630 + ((o::os).length + (c:ℝ))/2^50 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hk (normal d bits t rows hr os o h hn)))
  exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩

theorem local55 (os : List Op) (o : Op) (h : Slide.check n (o::os)) (hn : (o::os).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 55 bits t os o)) ≤ 1/2^40 := by
  have hl : ((o::os).length:ℝ) ≤ 847 := by exact_mod_cast hn
  refine (local_bound_of_rate 55 bits t rows rate55 os o h hn).trans ?_
  rw [Nat.cast_ofNat]
  linarith

theorem cone_eq (os : List Op) (o : Op) (v : Batch (n+1)) :
    fault d bits t (Cone.code n os o) (Cone.root n os o) v ↔ fault d bits t os o v := by
  obtain ⟨hl,hr⟩ := Cone.logic_pair bits os o
  obtain ⟨hu,hv⟩ := Cone.wires_pair bits v.1 v.2.1 v.2.2 t os o
  simp only [fault,accurate,Cone.gate_value,Cone.gate_logic,hl,hr,hu,hv]

theorem cone55 (os : List Op) (o : Op) (h : Slide.check n (Cone.schedule n os o))
    (hn : (Cone.schedule n os o).length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 55 bits t os o)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => (cone_eq 55 bits t os o v).mpr hv).trans
    (local55 bits t rows _ _ h hn)

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
