module
public import FormalProof4FHE.HasteBoots.HayateProfileResult

@[expose] public section
/-!
# Transferring a bound along actual verifier executions

Implication between the two checks is needed only when the driver
accepts. This accommodates invariants established by initialization.
Terminal states outside the image of the verifier are unrestricted.
-/
namespace FormalProof4FHE.HasteBoots.HayateCheckedPaths

open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateXofReader (Verifier)
open HayateFinitePath (Reads)
open HayateFull (Integrity probability)
open HayateFullEvents (Holds event mono restrict)
open HayateCircuit (Claim)
open scoped Classical
noncomputable section

variable {m l k : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier m S) (steps : ℕ) (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (X m) B → S) (verify : S → Prop)
    (ready : Reads v steps init verify) (c : S → Claim k)
    (first second : S → Prop)
    (cover : Holds v steps init verify (fun z => first z → second z))

include ready cover

theorem smaller (bad : Claim k → Prop) :
    probability v steps p q init (fun z => verify z ∧ first z) c bad ≤
      probability v steps p q init (fun z => verify z ∧ second z) c bad := by
  change event v steps p q init (fun z => verify z ∧ first z) (fun z => bad (c z)) ≤
    event v steps p q init (fun z => verify z ∧ second z) (fun z => bad (c z))
  rw [← restrict,← restrict]
  exact mono _ _ _ _ _ _ ready fun w z pass h => ⟨cover w z pass h.1,h.2⟩

theorem transfer (h : Integrity v steps p q init (fun z => verify z ∧ second z) c) :
    Integrity v steps p q init (fun z => verify z ∧ first z) c :=
  ⟨(smaller _ _ _ _ _ _ ready _ _ _ cover _).trans h.1,
   (smaller _ _ _ _ _ _ ready _ _ _ cover _).trans h.2⟩

end
end FormalProof4FHE.HasteBoots.HayateCheckedPaths
