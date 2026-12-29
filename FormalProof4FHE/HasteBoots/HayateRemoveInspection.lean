module
public import FormalProof4FHE.HasteBoots.HayateReferenceSecurity
public import FormalProof4FHE.HasteBoots.HayateApplication

@[expose] public section
/-!
# Removing the local inspection

If a verifier always satisfies the inspection on accepted paths,
the same bound holds for the original verdict. Otherwise only
accepted executions outside the inspection need an extra charge.
All probabilities use the same prover and verifier calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateRemoveInspection

open InputIndexedOracle (World)
open HayateByteDomain (D X)
open HayateXofReader (Verifier run)
open HayateArchive (State capture boot result value)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateFinitePath (Reads)
open HayateFull (Integrity probability loss)
open HayateFullEvents (Holds event mono split restrict)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateExtractor (recover)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 23000

variable {n k l : ℕ} {S B C : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (steps : ℕ) (p : Circuit n l B) (q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)
    (read : Reads v steps init verify) (check : State n S → Prop)

omit [Fintype B] [DecidableEq B] in
theorem reads (h : Reads v steps init verify) :
    Reads (capture v) steps (boot init) (fun s => verify s.1) := by
  intro y z pass
  apply HayateArchive.finite
  apply h
  rw [← value]
  exact pass

theorem same (c : S → C) (bad : C → Prop) :
    probability v steps p q init verify c bad =
      event (capture v) steps p q (boot init) (fun s => verify s.1) (fun s => bad (c s.1)) := by
  unfold event probability loss
  have eq (w : World) (s : S) : (run (capture v) w (s,[]) steps).1 =
      run v w s steps := value v w s steps
  simp only [boot,id_eq,eq]

def gap :=
  event (capture v) steps p q (boot init) (fun s => verify s.1) (fun s => ¬ check s)

def accepted (s : State n S) := verify s.1 ∧ check s

include read

theorem cost (c : S → C) (bad : C → Prop) :
    probability v steps p q init verify c bad ≤ gap v steps p q init verify check +
      probability (capture v) steps p q (boot init) (accepted verify check)
        (fun s => c s.1) bad := by
  rw [same]
  refine le_trans (split _ _ _ _ _ _ (reads _ _ _ _ read)
    (fun s => ¬ check s) (fun s => check s ∧ bad (c s.1)) ?_) ?_
  · intro y z
    dsimp only
    intro _ fail
    exact or_iff_not_imp_left.mpr (fun h => ⟨not_not.mp h,fail⟩)
  rw [restrict]
  exact le_rfl

theorem covered (yes : Holds (capture v) steps (boot init) (fun s => verify s.1) check)
    (c : S → C) (bad : C → Prop) :
    probability v steps p q init verify c bad ≤
      probability (capture v) steps p q (boot init) (accepted verify check)
        (fun s => c s.1) bad := by
  rw [same]
  refine le_trans (mono _ _ _ _ _ _ (reads _ _ _ _ read)
    (f := fun s => check s ∧ bad (c s.1)) ?_) ?_
  · intro y z
    dsimp only
    intro pass fail
    exact ⟨yes y z pass,fail⟩
  rw [restrict]
  exact le_rfl

variable (claim : S → Claim k)
    (secure : Integrity (capture v) steps p q (boot init) (accepted verify check) (fun s => claim s.1))

include secure

theorem transfer (yes : Holds (capture v) steps (boot init) (fun s => verify s.1) check) :
    Integrity v steps p q init verify claim :=
  ⟨(covered _ _ _ _ _ _ read check yes claim _).trans secure.1,
   (covered _ _ _ _ _ _ read check yes claim _).trans secure.2⟩

theorem total :
    probability v steps p q init verify claim fails ≤ gap v steps p q init verify check + 1/2^131 ∧
    probability v steps p q init verify claim (fun c => recover c = none) ≤
      gap v steps p q init verify check + 1/2^131 :=
  ⟨(cost _ _ _ _ _ _ read check claim _).trans (add_le_add le_rfl secure.1),
   (cost _ _ _ _ _ _ read check claim _).trans (add_le_add le_rfl secure.2)⟩

theorem pq128 (budget : gap v steps p q init verify check ≤ 7/2^131) :
    probability v steps p q init verify claim fails ≤ 1/2^128 ∧
    probability v steps p q init verify claim (fun c => recover c = none) ≤ 1/2^128 := by
  have h := total _ _ _ _ _ _ read check claim secure
  have bound : gap v steps p q init verify check + 1/2^131 ≤ 1/2^128 :=
    (add_le_add budget le_rfl).trans (by norm_num)
  exact ⟨h.1.trans bound,h.2.trans bound⟩

end
end FormalProof4FHE.HasteBoots.HayateRemoveInspection
