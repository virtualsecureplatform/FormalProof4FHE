module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackTerminal

@[expose] public section
/-! Recover the exact rotation and switching terminal predicates for the two submitted lookup proofs. -/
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
open HayateMultiplicity (Plan)
open HayateBundles (Tuple)
open Circuit (Lookup)
open Documents (Tables)
open HayateLookupRequests renaming plan → schedule
open HayateProductTree renaming Path → TreePath

theorem main_terminal (t : Documents.Tables v k e)
    {entry : HayateReadOpening.Entry (HayateLocations.count v k)}
    {o : HayateGkr.Output 17 (20+e)} {vs : Fin 18 → K}
    (read : Circuit.Lookup t.rotationRows entry o.tree.point)
    (checked : Equation HayateLookupRequests.main vs o)
    (computed : ∀ i, vs i = aggregate (HayateLookupRoutes.main v k) (roundOuter e) 18
      (List.ofFn o.tree.point) (fun z => (read.pull z).value entry.2) i) :
    t.rotationRows.data.terminal read.values o := by
  apply terminal
  exact (funext computed) ▸ checked

theorem key_terminal (t : Documents.Tables v k e)
    {entry : HayateReadOpening.Entry (HayateLocations.keyCount k)}
    {o : HayateGkr.Output 12 (10+e)} {vs : Fin 25 → K}
    (read : Circuit.Lookup t.switchingRows entry o.tree.point)
    (checked : Equation HayateLookupRequests.key vs o)
    (computed : ∀ i, vs i = aggregate (HayateLookupRoutes.key v k) (HayateStack.switching e) 11
      (List.ofFn o.tree.point) (fun z => (read.pull z).value entry.2) i) :
    t.switchingRows.data.terminal read.values o := by
  apply terminal
  exact (funext computed) ▸ checked

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
