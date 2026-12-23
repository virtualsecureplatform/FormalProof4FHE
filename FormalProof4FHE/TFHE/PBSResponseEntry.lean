module
public import FormalProof4FHE.TFHE.PBSResponseFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

variable (k : Fixed) (W : SwitchMasks)

/-- Exact W-independence after integrating the primary mask. The
translation may depend on the primary error and suffix. -/
theorem initial (S : Frame → Prop) :
    (ν).real {m | S (state t b 0 (attach k W) m)} =
      (ν).real {m | S (state t b 0 (attach k 0) m)} := by
  let η := Measure.pi (fun _ : Fin 1 => operand rows)
  let f (V : SwitchMasks) (e : Fin 1 → Word) (x : MasksIn 1) :=
    S (state t b 0 (attach k V) (x,e))
  have all (V : SwitchMasks) :
      (ν).real {m | S (state t b 0 (attach k V) m)} =
        ∑ e, η.real {e} * (𝔼 x, flag (f V e x)) := by
    have hp : MeasurePreserving Prod.swap (η.prod (uniform (MasksIn 1))) ν :=
      Measure.measurePreserving_swap
    rw [←hp.hasLaw.measureReal_eq (p := fun m => S (state t b 0 (attach k V) m))
      ((Set.to_countable _).measurableSet)]
    change (η.prod (uniform (MasksIn 1))).real {w | f V w.1 w.2} = _
    rw [Merge.split η _ (f V)]
    simp only [uniform_mean]
  rw [all,all]
  refine Finset.sum_congr rfl fun e _ => congrArg (η.real {e} * ·) ?_
  apply invariant (fun V => 𝔼 x, flag (f V e x))
  intro V d u
  let π := Equiv.ofBijective (Edge.translate b (k.1,k.2.1) e d u)
    (Finite.injective_iff_bijective.mp (Edge.injective b _ _ _ _))
  apply Fintype.expect_equiv π.symm
  intro x
  obtain ⟨m,rfl⟩ := π.surjective x
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun z => flag (S z)) (change t b k V e d u m)

theorem restricted (d : ℕ) (z : Frame) :
    Window.mass rows t b d 0 (attach k W) z = Window.mass rows t b d 0 (attach k 0) z := by
  let S (u : Frame) := (ActiveKey (secret k.1) ∧
    Backward.fits t d (attach k 0) u (Merge.intended b 0)) ∧ u = z
  simp only [Window.mass,Window.live,Nat.le_zero_eq,forall_eq]
  exact initial rows t b k W S
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
