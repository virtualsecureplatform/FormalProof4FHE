module
public import FormalProof4FHE.HasteBoots.HayateSwitchChannels
public import FormalProof4FHE.HasteBoots.HayateSwitchSimulation

@[expose] public section
/-! The prover chooses the role, initial oracle, weights and claimed targets.
One setup covers both branches and every statement. The bad event requires
acceptance with extraction failure, or exhaustion on the way to this event. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open Plan
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

open NativeFields HayateDesign

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}
theorem extend_bound {g : Game} {D n m : ℕ} (h : Bounded D n g) (le : n ≤ m) :
    Bounded D m g := by
  induction h generalizing m with
  | reject no => exact .reject no
  | step bad small _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step bad small fun x hx => ih x hx (by omega)

abbrev Claim (i : Fin 6) :=
  BaseWord i × (Input i → Ext) × (Bits (depth i) → Ext)

variable {s : Route (plan (E := Ext) g a i)}


def chosenOpening (src : Source Response s) : Script Response :=
  .send fun c : Claim i => src.opening (embed Ext c.1) c.2.1 c.2.2
    (extractionFailure g a i c.1 c.2.1 c.2.2)

theorem chosen_protected (src : Source Response s) {n : ℕ} (ex : Extracts s n) :
    Dialogue.Protected n (chosenOpening src) := by
  intro u
  let c : Claim i := u.1
  exact src.protected_opening (embed Ext c.1) c.2.1 c.2.2 _ (ex c.1 c.2.1 c.2.2) u.2

def joint (g : Fin 6 → Goldilocks) (a : Setup) : Script Response :=
  .send fun rotate : Bool =>
    if rotate then chosenOpening (rotateSource g a) else chosenOpening (switchSource g a)

theorem joint_protected (ex : Guaranteed g a) : Dialogue.Protected 25 (joint g a) := by
  intro u
  obtain ⟨role,u⟩ := u
  cases role with
  | false => exact extend_bound (chosen_protected (switchSource g a) ex.2.1 u) (by decide)
  | true => exact chosen_protected (rotateSource g a) ex.2.2 u

theorem live_protected : setupBound (fun a => Dialogue.Protected 25 (joint liveRoots a)) :=
  setup_mono live_interactive fun _ => joint_protected

/-- On a false list claim the extraction failure predicate is always true. -/
theorem false_fails (c : Claim i) (h : ¬BaseClaim g a i c.1 c.2.1 c.2.2) (z r) :
    extractionFailure g a i c.1 c.2.1 c.2.2 z r := by
  rintro ⟨b,hb,_,eq⟩
  have mem : b ∈ chosen g a i c.1 z r := by rw [hb]; simp
  exact h ⟨b,(mem_filter.mp mem).1,eq⟩

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch
