module
public import FormalProof4FHE.HasteBoots.HayateFiniteRead

@[expose] public section
/-!
# One ideal byte world for long quantum queries and streaming verification

Condition on the coordinates beyond the response prefixes.
This fixes both a reversible oracle algorithm and a short
classical verifier. They retain the same auxiliary bytes,
including at inputs used adaptively by both parties.
-/
namespace FormalProof4FHE.HasteBoots.HayateFull

open InputIndexedOracle (World law)
open HayateXofReader (Verifier combine run short)
open HayateFiniteRead (Finishes cost witnessed)
open HayateByteDomain (D X bytes)
open HayateByteCalls (tapes)
open HayateLong (Circuit extra)
open HayateClean (Work)
open HayateMeasured (ordinary)
open HayateCircuit (Claim)
open HayateExtractor (recover)
open HayateSecurity (fails)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 23000

variable {n k r : ℕ} {S B C : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (steps : ℕ) (p : Circuit n k B) (q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop) (claim : S → C) (bad : C → Prop)

def loss (w : World) (z : Work (D n) (X n) B) :=
  let s := run v w (init z) steps
  verify s ∧ bad (claim s)

def probability := ∫ w, cost p q (loss v steps init verify claim bad) w ∂law

theorem integrable (done : Finishes v steps init verify claim) :
    Integrable (cost p q (loss v steps init verify claim bad)) law :=
  HayateFiniteRead.integrable _ _ _ (witnessed _ _ _ _ _ done bad)

theorem fix (w : World) :
    (∫ y, cost p q (loss v steps init verify claim bad) (combine n w y) ∂law) =
    ordinary (short v w) steps (HayateLong.short p (w ∘ extra n k)) q init
      (fun s => verify s ∧ bad (claim s)) := by
  have e (y : World) : HayateLong.run p (combine n w y) q =
      HayateReversible.run (HayateLong.short p (w ∘ extra n k)) (tapes n y) q := by
    rw [← HayateLong.exact,HayateXofReader.tapes]
    have f : combine n w y ∘ extra n k = w ∘ extra n k :=
      HayateExtra.extra_eq _ _ (HayateLong.away _ _) _ _
    rw [f]
  unfold loss
  simp only [cost,e,ordinary,HayateXofReader.same]

theorem bound (done : Finishes v steps init verify claim) {ε : ℝ}
    (ok : ∀ w (c : HayateReversible.Circuit (D n) (X n) B),
      ordinary (short v w) steps c q init (fun s => verify s ∧ bad (claim s)) ≤ ε) :
    probability v steps p q init verify claim bad ≤ ε := by
  refine HayateSplice.bound (HayateExtra.core (bytes n))
    (integrable _ _ _ _ _ _ _ _ done) ?_
  intro w
  exact (fix v steps p q init verify claim bad w).le.trans (ok w _)

def Integrity (c : S → Claim r) :=
  probability v steps p q init verify c fails ≤ 1/2^131 ∧
  probability v steps p q init verify c (fun x => recover x = none) ≤ 1/2^131

theorem transfer (c : S → Claim r) (done : Finishes v steps init verify c)
    (ok : ∀ w (p' : HayateReversible.Circuit (D n) (X n) B),
      HayateByteSecurity.Integrity (short v w) p' steps q init verify c) :
    Integrity v steps p q init verify c :=
  ⟨bound _ _ _ _ _ _ _ _ done (fun w a => (ok w a).1),
   bound _ _ _ _ _ _ _ _ done (fun w a => (ok w a).2)⟩

end
end FormalProof4FHE.HasteBoots.HayateFull
