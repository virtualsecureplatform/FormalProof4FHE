module
public import FormalProof4FHE.TFHE.PBSPanelLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (rows : RowLaws stock) (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op) (o : Op)
variable (A : Book → Prop)

def survey (a : Batch (n+1)) :=
  Pinned.actual t bits os ((a.1,a.2.2.1,a.2.2.2.2),a.2.1) a.2.2.2.1

def firstMiss (a : Batch (n+1)) :=
  Tilt.failure bits t d (o::os) a ∧ ¬Tilt.failure bits t d os a ∧ A (survey t bits os a)

theorem inspect (hd : 42 ≤ d) (x : Hybrid.Base n) (V : SwitchMasks) :
    flag (firstMiss t d bits os o A (Hybrid.batch x V)) ≤ flag (Hybrid.excluded os o x) +
      flag (Pinned.first t d bits os o x V ∧ A (Pinned.actual t bits os x V)) := by
  refine flag_union ?_
  rintro ⟨hf,hp,ha⟩
  have hh := ((Occupancy.step_iff t d bits os o x hd V).mp hf).resolve_left hp
  exact or_iff_not_imp_left.mpr fun he => ⟨⟨⟨he,hp⟩,hh⟩,ha⟩

theorem first_miss (hd : 42 ≤ d) :
    (stockLaw rows (n+1)).real (Set.ofPred (firstMiss t d bits os o A)) ≤
      Hybrid.initial + Pinned.portion t d bits rows os o A := by
  rw [Hybrid.probability]
  refine le_trans ?_ (add_le_add (Hybrid.guard_cost rows n os o) le_rfl)
  rw [Pinned.portion,←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun x => ?_
  rw [←Fintype.expect_const (ι := SwitchMasks) (flag (Hybrid.excluded os o x)),
    ←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun V _ => inspect t d bits os o A hd x V
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
