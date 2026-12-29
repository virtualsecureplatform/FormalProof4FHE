module
public import FormalProof4FHE.HasteBoots.HayateJournal

@[expose] public section
/-!
# Integrity of an adaptively verified public claim

The classical machine outputs its final state. The instrumented
version retains a digest log as well. A successful check on that
state and log must cover failed extraction, including wrong
ciphertexts and handoffs.
-/
namespace FormalProof4FHE.HasteBoots.HayateResult

open HayateClean (Work)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateExtractor (recover)
open HayateReversible (Circuit)
open HayateAfter (Machine Event)
open HayateJournal (State chance)
open HayateQueryCosts (combined)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 20500

structure Check (D X S : Type) (k : ℕ) where
  claim : S → Claim k
  accept : Event D X (State X S)
  loss : Event D X (State X S)
  covers : ∀ t z, accept t z → fails (claim z.1) → loss t z

variable {D X R S : Type} {k : ℕ} (u : Check D X S k)

def breach : Event D X (State X S) := fun t z => u.accept t z ∧ fails (u.claim z.1)

def missed : Event D X (State X S) := fun t z => u.accept t z ∧ recover (u.claim z.1) = none

theorem same : missed u = breach u := by
  funext t z
  rw [missed,breach,HayateExtractor.failure]

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (m : Machine D X S) (n : ℕ) (p : Circuit D X R) (q : ℕ) (init : Work D X R → S)

def Sound :=
  let err := chance m n p q init (breach u)
  let total := chance m n p q init u.loss
  chance m n p q init (missed u) = err ∧ err ≤ total ∧
    total ≤ combined (2*(q+n)) ∧ total ≤ 1/2^131

theorem sound (limit : q+n ≤ 2^64+2^40)
    (h : chance m n p q init u.loss ≤ combined (2*(q+n))) :
    Sound u m n p q init := by
  refine ⟨congrArg (chance m n p q init) (same u),?_,h,
    h.trans (HayateQueryCosts.large (Nat.mul_le_mul_left _ limit))⟩
  exact HayateJournal.mono _ _ _ _ _ fun f z ok => u.covers _ _ ok.1 ok.2

theorem error (h : Sound u m n p q init) : chance m n p q init (breach u) ≤ 1/2^131 :=
  h.2.1.trans h.2.2.2

theorem extraction (h : Sound u m n p q init) : chance m n p q init (missed u) ≤ 1/2^131 :=
  h.1.le.trans (error u m n p q init h)

end
end FormalProof4FHE.HasteBoots.HayateResult
