module
public import FormalProof4FHE.TFHE.PBSScalarAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

def entryLaw := Measure.pi (fun _ : Fin 1 => operand rows)

instance entryProbability : IsProbabilityMeasure (entryLaw rows) := by
  unfold entryLaw
  infer_instance

/-- Integrate just the phase word and bit of the initial row, restricted
to an active key. No switch masks are drawn here. -/
def seed (g : Z × Bool → ℝ) :=
  ∑ e, (entryLaw rows).real {e} * 𝔼 m, flag (ActiveKey (secret k.1)) *
    g (start t b k (m,e), Merge.intended b 0)

theorem primary (P : Inputs 1 → Prop) :
    (ν).real {x | P x} =
      ∑ e, (entryLaw rows).real {e} * (𝔼 m, flag (P (m,e))) := by
  let η := entryLaw rows
  have hp : MeasurePreserving Prod.swap (η.prod (uniform (MasksIn 1))) ν :=
    Measure.measurePreserving_swap
  rw [←hp.hasLaw.measureReal_eq (p := P) ((Set.to_countable _).measurableSet)]
  change (η.prod (uniform (MasksIn 1))).real {w | P (w.2,w.1)} = _
  rw [Merge.split η _ (fun e m => P (m,e))]
  simp only [uniform_mean]
  rfl

theorem select (x : Inputs 1) (f : Frame → ℝ) :
    (∑ y, flag (Window.live t b d 0 κ x ∧ state t b 0 κ x = y) * f y) =
      pay t b d k f x := by
  classical
  rw [Finset.sum_eq_single (state t b 0 κ x)]
  · simp only [and_true,pay]
  · intro y _ h
    rw [flag_false (fun he => h he.2.symm),zero_mul]
  simp

theorem initial (f : Frame → ℝ) :
    (∑ y, Response.mass rows t b d k 0 y * f y) =
      seed rows t b k (rowValue t d k f) := by
  simp only [Response.mass,Window.mass,primary,Finset.sum_mul,mul_assoc,Finset.expect_mul]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,←Finset.expect_sum_comm,select,masks,seed]
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
