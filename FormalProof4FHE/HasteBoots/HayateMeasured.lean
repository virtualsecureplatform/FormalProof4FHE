module
public import FormalProof4FHE.HasteBoots.HayateByteCalls

@[expose] public section
/-!
# Probabilities in the byte-indexed world

The prover finishes with a computational basis measurement.
The verifier starts from the outcome, using the very same world.
The probability of a predicate on its ordinary final state is
unchanged by recording its reads. A predicate on the instrumented
state can also inspect the oracle table used in the experiment.
-/
namespace FormalProof4FHE.HasteBoots.HayateMeasured

open InputIndexedOracle (World law)
open HayateByteDomain (D X bytes)
open HayateByteCalls (Verifier machine tapes final run)
open HayateAfter (Event)
open HayateJournal (State)
open HayateResult (Check breach missed)
open HayateQueryCosts (combined)
open HayateWave (mass cut)
open HayateClean (Work)
open HayateReversible (Circuit)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23500

abbrev Test (n : ℕ) (S : Type) := Event (D n) (X n) (State (X n) S)

variable {n k : ℕ} {S R : Type} [Fintype R] [DecidableEq R]
    (a : Check (D n) (X n) S k) (v : Verifier n S) (steps : ℕ)
    (p : Circuit (D n) (X n) R) (q : ℕ) (init : Work (D n) (X n) R → S)

def probability (e : Test n S) : ℝ :=
  ∫ w, mass (cut (fun z => e (tapes n w) (final v w (init z) steps))
    (HayateReversible.run p (tapes n w) q)) ∂law

def ordinary (e : S → Prop) : ℝ :=
  ∫ w, mass (cut (fun z => e (run v w (init z) steps))
    (HayateReversible.run p (tapes n w) q)) ∂law

theorem exact (e : Test n S) :
    probability v steps p q init e =
      HayateJournal.chance (machine v) steps p q init e :=
  HayateLaw.exact (bytes n) p q
    (fun t z => e t (HayateJournal.result (machine v) t (init z) steps))

theorem unobserved (e : S → Prop) :
    ordinary v steps p q init e = probability v steps p q init (fun _ z => e z.1) := by
  unfold ordinary probability
  simp only [HayateByteCalls.faithful]

def Holds (e : Test n S) :=
  ∀ (w : World) (z : Work (D n) (X n) R), e (tapes n w) (final v w (init z) steps)

theorem split {e : Test n S} (f g : Test n S)
    (h : Holds v steps init (fun t z => e t z → f t z ∨ g t z)) :
    probability v steps p q init e ≤
      probability v steps p q init f + probability v steps p q init g := by
  rw [exact,exact,exact]
  unfold HayateJournal.chance HayateAfter.chance
  apply HayateReversible.split
  intro t z
  obtain ⟨w,rfl⟩ := HayateLaw.onto (bytes n) t
  exact h w z

theorem mono {e f : Test n S} (h : Holds v steps init (fun t z => e t z → f t z)) :
    probability v steps p q init e ≤ probability v steps p q init f := by
  rw [exact,exact]
  apply HayateJournal.mono
  intro t z
  obtain ⟨w,rfl⟩ := HayateLaw.onto (bytes n) t
  exact h w z

def Sound :=
  let err := probability v steps p q init (breach a)
  let total := probability v steps p q init a.loss
  probability v steps p q init (missed a) = err ∧ err ≤ total ∧
    total ≤ combined (2*(q+steps)) ∧ total ≤ 1/2^131

theorem sound (h : HayateResult.Sound a (machine v) steps p q init) :
    Sound a v steps p q init := by
  unfold Sound
  rw [exact,exact,exact]
  exact h

theorem error (h : Sound a v steps p q init) :
    probability v steps p q init (breach a) ≤ 1/2^131 :=
  h.2.1.trans h.2.2.2

theorem extraction (h : Sound a v steps p q init) :
    probability v steps p q init (missed a) ≤ 1/2^131 :=
  h.1.le.trans (error _ _ _ _ _ _ h)

end
end FormalProof4FHE.HasteBoots.HayateMeasured
