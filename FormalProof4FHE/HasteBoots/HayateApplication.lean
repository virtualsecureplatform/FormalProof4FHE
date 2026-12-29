module
public import FormalProof4FHE.HasteBoots.HayateFullEvents

@[expose] public section
/-!
# Stream verification and externally selected wires

A deterministic predicate may select the executions covered
by a conformance proof. Outside this set, or when the public
submission does not match the certified claim and output
selection, charge the whole acceptance mass. Charge a single
joint honest error for the requested plaintext condition.
-/
namespace FormalProof4FHE.HasteBoots.HayateApplication

open HayateByteDomain (D X)
open HayateXofReader (Verifier)
open HayateFinitePath (Reads)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateFull (Integrity)
open HayateFullEvents (Holds event split mono restrict)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateWired (Submission)
open Protocol13NoPowSecurity (GoldPbsOutput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 23000

variable {n l i k o : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (steps : ℕ) (p : Circuit n l B) (q : ℕ)
    (init : Work (D n) (X n) B → S)
    (verify : S → Prop) (read : Reads v steps init verify)
    (claim : S → Claim k) (x : S → Submission i k o)

def agrees (s : S) := claim s = (x s).batch ∧ (x s).matched

include read in
theorem wires (ok : Integrity v steps p q init verify claim)
    (same : Holds v steps init verify (agrees claim x)) :
    event v steps p q init verify (fun s => (x s).breach) ≤ 1/2^131 := by
  refine le_trans ?_ ok.1
  rw [← HayateFullEvents.byClaim]
  apply mono _ _ _ _ _ _ read
  intro w z
  dsimp only
  intro pass bad
  obtain ⟨e,linked⟩ := same w z pass
  rw [e]
  exact Submission.breach_failure _ linked bad

variable (admitted : S → Prop) (plain : S → (Fin o → GoldPbsOutput) → Prop)
    (ok : Integrity v steps p q init (fun s => verify s ∧ admitted s) claim)

def outside (s : S) := ¬ (admitted s ∧ agrees claim x s)
def honest (s : S) := ¬ plain s (x s).canonical
def error (s : S) := (x s).breach ∨ ¬ plain s (x s).outputs

theorem covered (s : S) (bad : error x plain s) :
    (outside claim x admitted s ∨ honest x plain s) ∨ admitted s ∧ fails (claim s) := by
  by_cases h : admitted s ∧ agrees claim x s
  · by_cases breach : (x s).breach
    · refine .inr ⟨h.1,?_⟩
      rw [h.2.1]
      exact Submission.breach_failure _ h.2.2 breach
    have e : (x s).outputs = (x s).canonical :=
      by_contra fun ne => breach (.inl (.inr ne))
    exact .inl (.inr (fun yes => bad.elim breach (fun no => no (e.symm ▸ yes))))
  exact .inl (.inl h)

include read ok

theorem total :
    event v steps p q init verify (error x plain) ≤
      event v steps p q init verify (outside claim x admitted) +
      event v steps p q init verify (honest x plain) + 1/2^131 := by
  refine (split _ _ _ _ _ _ read
    (fun s => outside claim x admitted s ∨ honest x plain s)
    (fun s => admitted s ∧ fails (claim s)) (fun _ _ _ => covered _ _ _ _ _)).trans ?_
  apply add_le_add
  · exact split _ _ _ _ _ _ read _ _ fun _ _ _ h => h
  rw [restrict]
  exact ok.1

theorem pq128
    (extra : event v steps p q init verify (outside claim x admitted) +
      event v steps p q init verify (honest x plain) ≤ 7/2^131) :
    event v steps p q init verify (error x plain) ≤ 1/2^128 :=
  (total _ _ _ _ _ _ read _ _ _ _ ok).trans ((add_le_add extra le_rfl).trans (by norm_num))

end
end FormalProof4FHE.HasteBoots.HayateApplication
