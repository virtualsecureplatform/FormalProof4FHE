module
public import FormalProof4FHE.HasteBoots.WhirMultiSchedule

@[expose] public section
/-! Repeated selection from a registered catalog needs no observation
budget. Bound failure over all rounds and all adaptive schedules. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiReuse
open InputIndexedOracle MeasureTheory
open WhirMultiComplete (Job Registry invalid registered)
open WhirMultiDomains (tapes)
open WhirMultiSchedule (delivered run)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open OracleProgram (Program)
noncomputable section

variable (t : Trusted) (c : Context) {N R : ℕ} (jobs : Fin N → Job)
    (choices : Registry N → Fin R → Fin N → Choice)

def plan (p : Registry N) (r : Fin R) (i : Fin N) : Program Choice :=
  .pure (choices p r i)

def fails (z : World) :=
  let tape := tapes z
  let reg := registered t c jobs tape.1
  invalid t c jobs tape.1 ∨
  ∃ (schedule : World → ℕ → Fin R × Fin N) (step : ℕ),
    let p := schedule z step
    ¬ delivered t c (jobs p.2) (reg p.2) (plan choices reg p.1 p.2) tape.2

theorem unlimited :
    law {z | fails t c jobs choices z} ≤
      (N : ENNReal) * (1 / 2^460) + R * ((N : ENNReal) * (1 / 2^128)) := by
  refine (measure_mono ?_).trans
    (WhirMultiSchedule.adaptive t c jobs (plan choices) (fun _ _ _ _ => Nat.zero_le _))
  rintro z (bad|⟨schedule,step,no⟩)
  · exact Or.inl bad
  · exact Or.inr ⟨fun u _ => (schedule u step).2,fun ok => no (ok (schedule z step).1)⟩

end
end FormalProof4FHE.HasteBoots.WhirMultiReuse
