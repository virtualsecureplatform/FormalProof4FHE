module
public import FormalProof4FHE.HasteBoots.HayateStatementReader
public import FormalProof4FHE.HasteBoots.HayateLeafSecurity

@[expose] public section
/-!
# Restoring both gate operands after public statement checking

Only the packet compared with the page uses a representative of
the summed input. This transformation leaves the event in each
of the two probability statements identical on every run.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementTransfer

open HayateByteDomain (D X)
open HayateCircuit (Claim)
open HayateObserved (Packet)
open HayateLocations (Version)
open HayatePublicClaim (normal)
open HayateSecurity (fails)
open HayateExtractor (recover)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateFull (Integrity probability loss)
open HayateClean (Work)
open HayateLong (Circuit)
open HayateCommands (Mode)
open HayateArchive (State)
open HayateXofReader (Verifier)
open HayateReference (claim)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

variable {n k r l : ℕ} {S P Q B : Type} {prof : Protocol16BlowupProfile}
    (v : Version) (fallback : Claim k) (out : Packet S P Q prof r k)

def packet : Packet S P Q prof r k := fun z => (normal v (out z).1,(out z).2)

theorem reports (z : State n (Option (Mode S))) :
    claim (normal v fallback) (packet v out) z = normal v (claim fallback out z) := by
  rcases z with ⟨_|(_|_),_⟩ <;> rfl

variable [Fintype B] [DecidableEq B] (m : Verifier n S) (steps : ℕ)
    (p : Circuit n l B) (q : ℕ) (init : Work (D n) (X n) B → S)
    (accept : S → Prop) (a b : S → Claim k)

theorem event (e : ∀ z, b z = normal v (a z)) (bad : Claim k → Prop)
    (same : ∀ x, bad (normal v x) ↔ bad x) :
    probability m steps p q init accept a bad = probability m steps p q init accept b bad := by
  have eq : loss m steps init accept a bad = loss m steps init accept b bad := by
    funext w z
    unfold loss
    dsimp only
    rw [e,same]
  unfold probability
  rw [eq]

theorem transfer (e : ∀ z, b z = normal v (a z))
    (ok : Integrity m steps p q init accept b) : Integrity m steps p q init accept a := by
  unfold Integrity
  rw [event v m steps p q init accept a b e fails (HayatePublicClaim.failure v),
    event v m steps p q init accept a b e (fun c => recover c = none)
      (fun c => by rw [HayatePublicClaim.recovered])]
  exact ok

end
end FormalProof4FHE.HasteBoots.HayateStatementTransfer
