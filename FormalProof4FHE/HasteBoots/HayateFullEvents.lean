module
public import FormalProof4FHE.HasteBoots.HayatePq128

@[expose] public section
/-!
# Events at the ordinary streaming verifier

All events below are intersected with acceptance. Only accepting
executions need finite reads. The predicates are allowed to
inspect the full final state, including the submitted statement.
-/
namespace FormalProof4FHE.HasteBoots.HayateFullEvents

open HayateByteDomain (D X)
open HayateXofReader (Verifier run)
open HayateFinitePath (Reads)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateFull (probability loss)
open HayateFiniteRead (cost)
open InputIndexedOracle (World law)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

variable {n l : ℕ} {S B C : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (steps : ℕ) (p : Circuit n l B) (q : ℕ)
    (init : Work (D n) (X n) B → S)
    (verify : S → Prop) (read : Reads v steps init verify)

def event (e : S → Prop) := probability v steps p q init verify id e

def Holds (e : S → Prop) :=
  ∀ (w : World) z, let s := run v w (init z) steps
    verify s → e s

theorem byClaim (claim : S → C) (bad : C → Prop) :
    event v steps p q init verify (fun s => bad (claim s)) =
    probability v steps p q init verify claim bad := rfl

theorem restrict (a e : S → Prop) :
    event v steps p q init verify (fun s => a s ∧ e s) =
    event v steps p q init (fun s => verify s ∧ a s) e := by
  unfold event probability loss
  simp only [id_eq,and_assoc]

include read

theorem integrable (e : S → Prop) :
    Integrable (cost p q (loss v steps init verify id e)) law :=
  HayateFull.integrable _ _ _ _ _ _ _ _ (HayateFinitePath.finishes _ _ _ _ _ read)

theorem mono {e f : S → Prop} (h : Holds v steps init verify (fun s => e s → f s)) :
    event v steps p q init verify e ≤ event v steps p q init verify f := by
  refine integral_mono (integrable _ _ _ _ _ _ read e) (integrable _ _ _ _ _ _ read f) ?_
  intro w
  exact HayateWave.mono (fun z a => ⟨a.1,h w z a.1 a.2⟩) _

theorem split {e : S → Prop} (f g : S → Prop)
    (h : Holds v steps init verify (fun s => e s → f s ∨ g s)) :
    event v steps p q init verify e ≤
      event v steps p q init verify f + event v steps p q init verify g := by
  have a := integrable v steps p q init verify read f
  have b := integrable v steps p q init verify read g
  unfold event probability
  rw [← integral_add a b]
  refine integral_mono (integrable _ _ _ _ _ _ read e) (a.add b) ?_
  intro w
  refine le_trans ?_ (HayateWave.split (loss v steps init verify id f w)
    (loss v steps init verify id g w) (HayateLong.run p w q))
  refine HayateWave.mono ?_ _
  intro z bad
  exact (h w z bad.1 bad.2).imp (fun y => ⟨bad.1,y⟩) (fun y => ⟨bad.1,y⟩)

end
end FormalProof4FHE.HasteBoots.HayateFullEvents
