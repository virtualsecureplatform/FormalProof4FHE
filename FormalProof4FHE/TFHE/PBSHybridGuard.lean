module
public import FormalProof4FHE.TFHE.PBSHybridInput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

def required (os : List Op) (i : ℕ) := if i < os.length then d else width

def excluded (os : List Op) (o : Op) (x : Base n) :=
  ¬ActiveKey (secret x.1.1) ∨ wide os o.1 x.2 ∨ wide os o.2 x.2

def initial : ℝ := 1/2^630 + (1/2^512 + 1/2^512)

theorem guard_cost (n : ℕ) (os : List Op) (o : Op) :
    mean rows (fun x : Base n => flag (excluded os o x)) ≤ initial := by
  have he : mean rows (fun x : Base n => flag (excluded os o x)) =
      (base rows n).real (Set.ofPred (excluded os o)) := by
    have hh := Merge.exchange (base rows n) (fun x (_ : Unit) => excluded os o x)
    simp only [Fintype.expect_const] at hh
    exact hh.symm
  rw [he]
  have hs : HasLaw (fun x : Base n => x.1.1) (uniform Secret) (base rows n) :=
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  have hp : HasLaw (fun x : Base n => x.2) (inputLaw rows (n+1)) (base rows n) :=
    measurePreserving_snd.hasLaw
  have hk := Precise.inactive rows
  have hl := wide_le rows n os o.1
  have hr := wide_le rows n os o.2
  rw [←hs.measureReal_eq (p := fun k => ¬ActiveKey (secret k))
    ((Set.to_countable _).measurableSet)] at hk
  rw [←hp.measureReal_eq (p := wide os o.1) ((Set.to_countable _).measurableSet)] at hl
  rw [←hp.measureReal_eq (p := wide os o.2) ((Set.to_countable _).measurableSet)] at hr
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add hk ((measureReal_union_le _ _).trans (add_le_add hl hr))))
  exact fun _ h => h
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
