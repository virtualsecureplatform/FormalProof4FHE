module
public import FormalProof4FHE.HasteBoots.HayateMeterBook
public import FormalProof4FHE.HasteBoots.HayateProofRecord

@[expose] public section
/-!
# Removing the counter while retaining the acceptance test

The ordinary verifier can check the length of the retained book
instead of carrying an extra state field. The two acceptance
events agree on every world and prover output. All checks on
the packet and the stored key remain in place.
-/
namespace FormalProof4FHE.HasteBoots.HayateBudgetEvents

open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayatePreprocess (cost Setup)
open HayatePublicStart (verifier start run)
open HayateCommands (Driver Mode)
open HayateMetered (driver check)
open HayateMeterBook (Log update)
open HayateSuffixCapture (trim record)
open HayateArchive (boot capture Book)
open HayateReference (finish)
open HayatePreprocessed (State)
open HayateFull (Integrity probability loss)
open HayateRemoveInspection (accepted)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateCircuit (Claim)
open HayateFlow (Cursor)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {m k l : ℕ} {S B : Type} (prof : Protocol16BlowupProfile)
    (extra : ℕ) (verify : State S → Prop)
    (test : Log m S → Prop) (test' : Log m (ℕ × S) → Prop)
    (c : Option (Mode (State S)) → Claim k)
    (c' : Option (Mode (State (ℕ × S))) → Claim k)

def enforce (z : Log m S) := (cost prof + extra) + z.2.length ≤ 2^40 ∧ test z

variable (agree : ∀ (a : Cursor) (z : State S) (b : Book m),
      test' (update (some (.ready a z),b)) ↔ test (some (.ready a z),b))
    (same : ∀ (a : Cursor) (z : State S) (n : ℕ),
      c' (some (.ready a (z.1,n,z.2))) = c (some (.ready a z)))

include agree same

theorem atState (z : Log m S) (bad : Claim k → Prop) :
    (accepted (finish (check prof extra verify)) test' (update z) ∧ bad (c' (update z).1)) ↔
      (accepted (finish verify) (enforce prof extra test) z ∧ bad (c z.1)) := by
  rcases z with ⟨_|(⟨a,z⟩|_),b⟩
  · exact iff_of_false (fun h => h.1.1) (fun h => h.1.1)
  · change (((cost prof + extra + b.length ≤ 2^40 ∧ verify z) ∧
        test' (update (some (.ready a z),b))) ∧ bad (c' (some (.ready a (z.1,b.length,z.2))))) ↔ _
    rw [agree,same]
    unfold accepted enforce
    simp only [finish]
    tauto
  exact iff_of_false (fun h => h.1.1) (fun h => h.1.1)

variable [Fintype B] [DecidableEq B] (d : Setup → Driver S) (p : Circuit m l B)
    (steps q : ℕ) (init : Work (D m) (X m) B → S) (key : Key) (limit : 1830 ≤ m)

local notation "drv" => verifier m prof d
local notation "counted" => verifier m prof (driver d)
local notation "j" => (cost prof + steps)
local notation "initial" => start prof key ∘ init
local notation "beginAt" => start prof key ∘ HayateMetered.init init
local notation "good" => accepted (finish verify) (enforce prof extra test ∘ trim (cost prof))
local notation "guarded" => accepted (finish (check prof extra verify)) test'

include limit

theorem event (bad : Claim k → Prop) :
    probability (record counted (cost prof)) j p q (boot (beginAt)) guarded (c' ∘ Prod.fst) bad =
      probability (capture drv) j p q (boot (initial)) good (c ∘ Prod.fst) bad := by
  rw [HayateSuffixCapture.mass counted (cost prof) steps p q (beginAt) guarded c' bad
    (fun w i => HayatePublicTrace.count m prof key (driver d) w (0,init i) limit)]
  unfold probability
  have eq : loss (capture counted) j (boot (beginAt)) (guarded ∘ trim (cost prof))
      (c' ∘ Prod.fst) bad = loss (capture drv) j (boot (initial)) good (c ∘ Prod.fst) bad := by
    funext w i
    apply propext
    let z := trim (cost prof) (run m prof key d w (init i) steps)
    let y := trim (cost prof) (run m prof key (driver d) w (0,init i) steps)
    change (guarded y ∧ bad (c' y.1)) ↔
      (accepted (finish verify) (enforce prof extra test) z ∧ bad (c z.1))
    have equal : y = update z := HayateMeterBook.same m prof key d w (init i) steps limit
    rw [equal]
    exact atState prof extra verify test test' c c' agree same z bad
  rw [eq]

theorem transfer
    (h : Integrity (record counted (cost prof)) j p q (boot (beginAt)) guarded (c' ∘ Prod.fst)) :
    Integrity (capture drv) j p q (boot (initial)) good (c ∘ Prod.fst) := by
  unfold Integrity at h
  rw [event prof extra verify test test' c c' agree same d p steps q init key limit,
    event prof extra verify test test' c c' agree same d p steps q init key limit] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateBudgetEvents
