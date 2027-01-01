module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackPadding

@[expose] public section
/-! Turn checked lookup leaf equations on the projected source values into the registry terminal equation. -/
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

variable (spec : Fin (j+1) → Spec s) (p : Routes s g r) (l : HayateStack.Layout)
    (fit : l.split + l.gates ≤ n+1) (split : d ≤ n+1-l.gates)
    (jobs : HayateMultiplicity.Plan (Tuple r) (j+1) (j+1)) (eq : schedule spec (p.sources d l) jobs.fits = jobs)
    (m : HayateMultiplicity.Counts (j+1)) (valid : HayateMultiplicity.Valid jobs (n+1) m)
    (path : TreePath (j+1) n) (width : j+1 ≤ 18) (height : n+1 ≤ 31)
    {entry : HayateReadOpening.Entry r}

theorem terminal
    (read : Lookup (Documents.compile spec p l fit split jobs eq m valid path width height)
      entry out.tree.point)
    (ok : Equation spec
      (aggregate p l d (List.ofFn out.tree.point) (fun z => (read.pull z).value entry.2)) out) :
    (Documents.compile spec p l fit split jobs eq m valid path width height).data.terminal
      read.values out := by
  intro i
  refine (ok i).trans ?_
  apply congrArg ((out.coins i).2 + ·)
  apply congrArg (fun f => WhirAuxLinear.combine f (out.coins i).1)
  funext h
  exact (column_value (p := p) (d := d) (l := l) (xs := List.ofFn out.tree.point)
    (a := fun z => (read.pull z).value entry.2) (spec i) h).symm

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
