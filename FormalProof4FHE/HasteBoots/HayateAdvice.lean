module
public import FormalProof4FHE.HasteBoots.HayateExtra
public import FormalProof4FHE.HasteBoots.HayateByteSecurity

@[expose] public section
/-!
# Provers with auxiliary oracle bytes

Fix any finite list of coordinates outside the core table.
The prover may know all these bytes for free. This is enough
to implement longer queries while preserving interference
at every address of the verifier's table.
-/
namespace FormalProof4FHE.HasteBoots.HayateAdvice

open InputIndexedOracle (Byte Coordinate World law)
open HayateByteDomain (D X bytes)
open HayateByteCalls (Verifier run tapes machine)
open HayateClean (Work)
open HayateExtra (Other)
open HayateWave (mass cut)
open HayateReversible (Circuit)
open HayateRandomTape (Table)
open HayateMeasured (ordinary)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

variable {n : ℕ} {R U S : Type} [Fintype R] [DecidableEq R] [Fintype U]
    (extra : U → Coordinate) (p : (U → Byte) → Circuit (D n) (X n) R)
    (q : ℕ) (v : Verifier n S) (steps : ℕ)
    (init : Work (D n) (X n) R → S) (bad : S → Prop)

def probability :=
  ∫ w : World, mass (cut (fun z => bad (run v w (init z) steps))
    (HayateReversible.run (p (w ∘ extra)) (tapes n w) q)) ∂law

def loss (a : U → Byte) (t : Table (D n) (X n)) :=
  mass (cut (fun z => bad (HayateAfter.run (machine v) t (init z) steps))
    (HayateReversible.run (p a) t q))

omit [Fintype U] in
theorem point (w : World) (a : U → Byte) :
    loss p q v steps init bad a (tapes n w) =
      mass (cut (fun z => bad (run v w (init z) steps)) (HayateReversible.run (p a) (tapes n w) q)) := by
  simp only [loss,HayateByteCalls.equal]

omit [Fintype R] [DecidableEq R] [Fintype U] in
theorem tab (n : ℕ) : HayateLaw.table (bytes n) = tapes n := rfl

theorem uniform (away : Other (bytes n) extra) : probability extra p q v steps init bad =
    ∫ w : World, ordinary v steps (p (w ∘ extra)) q init bad ∂law := by
  have h := HayateExtra.average (bytes n) extra (loss p q v steps init bad) away
  simp only [tab,point] at h
  exact h

theorem bound (away : Other (bytes n) extra) {ε : ℝ}
    (ok : ∀ a, ordinary v steps (p a) q init bad ≤ ε) :
    probability extra p q v steps init bad ≤ ε := by
  have h := HayateExtra.bound (bytes n) extra (loss p q v steps init bad) away (ε := ε)
  simp only [tab,point] at h
  exact h ok

end
end FormalProof4FHE.HasteBoots.HayateAdvice
