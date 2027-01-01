module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackColumns

@[expose] public section
/-! Account for the zero-filled gates of both compiled lookup layouts when the batch length is not a power of two. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateLookupRoutes (Routes)
open HayateLookupRequests (Spec)
open HayateLookupColumns (direct linear column row_sum)
open HayateRegistry (Column)
open HayateGoldSix (K)
open HayateStack (Layout roundOuter switching)
open HayateGateProjection (weighted)
open HayatePullback (get)
open HayateOpening (weights)
open HayateReadOpening (Entry)
open HayateLocations (Version count keyCount)
open HayateGkr (Output)
open WhirSharedSumcheck (folds)
open WhirAuxLinear (combine)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Feedback
variable {s g r j n d k e : ℕ} {v : Version}
    {l : HayateStack.Layout} {p : Routes s g r} {xs : List K} {a : Fin g → K}
    {spec : Fin (j+1) → Spec s} {values : Fin s → K} {out : HayateGkr.Output j n}

theorem aggregate_weighted (fit : k ≤ 2^l.gates) (i : Fin s)
    (padding : ∀ b, k ≤ b → ∀ u, p.route i b u = none) :
    aggregate p l d xs a i = HayateGateProjection.weighted (l.index xs)
      (fun b : Fin k => contribution p l d xs a i b.val) := by
  unfold aggregate HayateGateProjection.weighted
  apply Eq.symm
  rw [Fin.sum_univ_eq_sum_range (fun b =>
    HayateOpening.weights (l.index xs) b * contribution p l d xs a i b)]
  apply Finset.sum_subset (Finset.range_mono fit)
  intro b _ outside
  have late : k ≤ b := by simpa using outside
  rw [contribution,← HayateProductLayer.dot_read]
  simp [WhirSharedSumcheck.dot,padding b late,HayatePullback.get]

theorem main_aggregate (fit : k ≤ 2^e) (a : Fin (k*54) → K) (i : Fin 18) :
    aggregate (HayateLookupRoutes.main v k) (roundOuter e) 18 xs a i =
      HayateGateProjection.weighted ((roundOuter e).index xs) (fun b : Fin k =>
        contribution (HayateLookupRoutes.main v k) (roundOuter e) 18 xs a i b.val) := by
  apply aggregate_weighted (k := k) fit
  intro b late u
  simp only [HayateLookupRoutes.main,dite_eq_right (Nat.not_lt.mpr late)]

theorem key_aggregate (fit : k ≤ 2^e) (a : Fin (k*25) → K) (i : Fin 25) :
    aggregate (HayateLookupRoutes.key v k) (HayateStack.switching e) 11 xs a i =
      HayateGateProjection.weighted ((HayateStack.switching e).index xs) (fun b : Fin k =>
        contribution (HayateLookupRoutes.key v k) (HayateStack.switching e) 11 xs a i b.val) := by
  apply aggregate_weighted (k := k) fit
  intro b late u
  simp only [HayateLookupRoutes.key,dite_eq_right (Nat.not_lt.mpr late)]

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
