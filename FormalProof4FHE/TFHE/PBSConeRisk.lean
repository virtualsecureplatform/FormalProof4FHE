module
public import FormalProof4FHE.TFHE.PBSConePrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def gap (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ fits n 847 os o ∧ ¬ Layer.missed bits t v os ∧ Layer.failedHere bits t os o v ∧
  ¬ test (secret v.1) t (Shared.Circuit.source bits)
      (Circuit.inputs bits v.1 v.2.1) os o v.2.2

def remainder (v : Batch (n+1)) : List Op → Prop
  | [] => False
  | o::os => remainder v os ∨ gap bits t os o v

def risk (os : List Op) (v : Batch (n+1)) :=
  Layer.incident bits t os v ∧ ¬ remainder bits t v os

theorem reduce (os : List Op) (o : Op) (v : Batch (n+1)) (h : risk bits t (o::os) v) :
    risk bits t os v ∨ (Layer.wideRead os o.1 v ∨ Layer.wideRead os o.2 v) ∨ paid bits t os o v := by
  by_cases hp : Layer.missed bits t v os
  · exact .inl ⟨⟨h.1.1,hp⟩,fun he => h.2 (.inl he)⟩
  right
  rcases Layer.incident_step bits t os o v h.1 with hi|he|hf
  · exact False.elim (hp hi.2)
  · exact .inl he
  exact .inr ⟨hf,or_iff_not_imp_left.mpr fun hn => not_not.mp fun ht =>
    h.2 (.inr ⟨hn,hp,hf,ht⟩)⟩

theorem risk_bound (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (risk bits t os)) ≤
      os.length * (1/2^79) + (total n os:ℝ)/2^50 := by
  induction os with
  | nil =>
    have hh : Set.ofPred (risk bits t []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hp => hp.1.2
    simp [hh,total]
  | cons o os ih =>
    have hr := (measureReal_union_le _ _).trans
      (add_le_add (Layer.read_bound (n := n) rows os o.1) (Layer.read_bound (n := n) rows os o.2))
    have hs := (measureReal_union_le _ _).trans (add_le_add hr (paid_bound bits rows t os o))
    refine (measureReal_mono fun v hv => reduce bits t os o v hv).trans
      ((measureReal_union_le _ _).trans ((add_le_add ih hs).trans ?_))
    rw [List.length_cons,Nat.cast_succ,total,Nat.cast_add]
    exact le_of_eq (by ring)

theorem split_bound (os : List Op) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤
      (1/2^44 + 1/2^630 + os.length * (1/2^79) + (total n os:ℝ)/2^50) +
        (stockLaw rows (n+1)).real {v | remainder bits t v os} := by
  let μ := stockLaw rows (n+1)
  have hk : μ.real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) μ := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := (measureReal_union_le _ _).trans (add_le_add hk (risk_bound bits rows t os))
  rw [add_assoc (1/2^44 + 1/2^630)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hh le_rfl))
  intro v hv
  exact or_iff_not_imp_right.mpr fun hn =>
    or_iff_not_imp_left.mpr fun he => ⟨⟨he,hv⟩,hn⟩

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
