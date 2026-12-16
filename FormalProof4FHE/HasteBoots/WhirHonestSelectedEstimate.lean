module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedSampling
import all FormalProof4FHE.HasteBoots.WhirHonestQueryBounds

@[expose] public section
/-! Calibrate completion from individual recipes, including arbitrary digest-indexed families. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedEstimate
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryInputs (Inputs fixed plans space sources)
open WhirHonestQueryOutput (computed correct)
open WhirHonestQueryBounds (failure)
open WhirHonestProducerRisk (pool)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestCompletionScore (price fits exactTest)
open WhirHonestFixedSampling (commands)
open WhirHonestCompletionLimit (through limit)
open WhirHonestPostRisk (profiles)
open WhirHonestGateCover (isolation)
noncomputable section

variable (i : Inputs) {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)

set_option maxHeartbeats 600000 in
theorem estimate (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestSeedRows.test (fixed i) (plans i r) = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E) :
    law (failure i aux l fields v) ≤ price i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card := by
  obtain ⟨first,sep⟩ := (isolation l).mpr ⟨w0,w3⟩
  let j := computed i
  have h := WhirHonestSelectedSampling.completion (fixed j) (plans j) (space j) aux l fields v
    tries route (sources j) (fun r => (WhirHonestQueryBounds.same_rows i r).trans (rows r))
    (correct i) fuel E (fun r => bound r) grind first sep
  unfold j at h
  rw [WhirHonestQueryBounds.same_risk] at h
  exact h

theorem calibrated (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestSeedRows.test (fixed i) (plans i r) = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E)
    (pass : fits i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card = true) :
    law (failure i aux l fields v) ≤ 1 / 2^128 :=
  (estimate i aux l fields v tries route rows fuel grind w0 w3 E bound).trans
    ((exactTest ..).mp pass)

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedEstimate
