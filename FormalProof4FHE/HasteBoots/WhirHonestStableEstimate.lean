module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedTable
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedCells
import all FormalProof4FHE.HasteBoots.WhirHonestQueryBounds

@[expose] public section
/-! Derive retry fuel from the score and preserve seed gate checks when computing the output. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStableEstimate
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

theorem same_rows (r : Digest) :
    WhirHonestStableRows.test (fixed (computed i)) (plans (computed i) r) r =
      WhirHonestStableRows.test (fixed i) (plans i r) r := by
  have h := (WhirHonestQueryOutput.preserved i.claim
    (WhirPbsHonest.honest i.claim i.aux (i.wiring r))).1
  unfold WhirHonestStableRows.test WhirHonestStableRows.slots WhirHonestStableRows.indices
  change WhirHonestStableRows.check i.aux (plans i r).base.job.layout.plan.template
    (WhirPbsPlacement.gateEnd (plans i r).base.job)
    ((WhirPbsCompiler.compile (WhirHonestQueryOutput.evaluate i.claim)
      (WhirPbsHonest.honest i.claim i.aux (i.wiring r))).mul.map fun p => p.idx.val) = _
  rw [h]
  rfl

theorem fuel (f j e u t : ℕ) (grind : g = 17 ∨ g = 18)
    (ht : 4*(2^g * 267) ≤ t) (pass : fits f j e u t (profiles aux).card = true) : 9 ≤ f := by
  have hd : 1 ≤ (profiles aux).card := Finset.card_pos.mpr ⟨aux.first.profile,by simp [profiles]⟩
  have ht' : 4*(2^17 * 267) ≤ t := by
    apply le_trans _ ht
    rcases grind with rfl|rfl <;> decide
  by_contra! h
  rw [WhirHonestCompletionScore.eightTooShort _ _ _ _ _ _ (by omega) ht' hd] at pass
  contradiction

set_option maxHeartbeats 600000 in
theorem estimate (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E) :
    law (failure i aux l fields v) ≤ price i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card := by
  obtain ⟨first,sep⟩ := (isolation l).mpr ⟨w0,w3⟩
  let j := computed i
  have h := WhirHonestSelectedSampling.completionStable (fixed j) (plans j) (space j) aux l fields v
    tries route (sources j) (fun r => (same_rows i r).trans (rows r))
    (correct i) fuel E (fun r => bound r) grind first sep
  unfold j at h
  rw [WhirHonestQueryBounds.same_risk] at h
  exact h

theorem calibrated (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true)
    (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (E : ℕ) (bound : ∀ r, (pool (plans i r)).card ≤ E)
    (pass : fits i.c.fuel (commands l (fixed i)) E
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card = true) :
    law (failure i aux l fields v) ≤ 1 / 2^128 := by
  have hf := fuel aux _ _ _ _ _ grind (by
    rw [WhirHonestCompletionLimit.formula]
    exact Nat.le_add_left _ _) pass
  exact (estimate i aux l fields v tries route rows (by omega) grind w0 w3 E bound).trans
    ((exactTest ..).mp pass)

theorem cells (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestStableRows.test (fixed i) (plans i r) r = true)
    (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (pass : fits i.c.fuel (commands l (fixed i)) (WhirHonestSelectedCells.bound (fixed i))
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card = true) :
    law (failure i aux l fields v) ≤ 1 / 2^128 :=
  calibrated i aux l fields v tries route rows grind w0 w3 _
    (fun r => WhirHonestSelectedCells.recipe _ (plans i r)) pass

end
end FormalProof4FHE.HasteBoots.WhirHonestStableEstimate
