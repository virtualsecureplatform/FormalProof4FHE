module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFeedbackPair
public import FormalProof4FHE.HasteBoots.HayateGateProjection
public import FormalProof4FHE.HasteBoots.HayateTerminalLeaf

@[expose] public section
/-! Evaluate ordinary and affine lookup columns at the terminal point using the same physical claims. -/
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

def contribution (p : Routes s g r) (l : HayateStack.Layout) (d : ℕ) (xs : List K)
    (a : Fin g → K) (i : Fin s) (b : ℕ) :=
  folds ((l.point xs).drop d) (fun m => HayatePullback.get (p.route i b m) a) 0

def aggregate (p : Routes s g r) (l : HayateStack.Layout) (d : ℕ) (xs : List K) (a : Fin g → K)
    (i : Fin s) :=
  ∑ b ∈ Finset.range (2^l.gates), HayateOpening.weights (l.index xs) b * contribution p l d xs a i b

theorem direct_value (i : Fin s) :
    (direct p i).value l xs d a = aggregate p l d xs a i := by
  change 0 + ∑ _ : Fin 1, (1 : K) * aggregate p l d xs a i = _
  rw [Fin.sum_univ_one,one_mul,zero_add]

theorem linear_value (c : HayateLookupRequests.Affine s) :
    (linear p c).value l xs d a = HayateTerminalLeaf.affine c (aggregate p l d xs a) :=
  congrArg (HayateLookupTables.cast c.constant + ·) (row_sum c.terms
    (fun t => HayateLookupTables.cast t.1 * aggregate p l d xs a t.2))

theorem column_value (t : Spec s) (i : Fin (t.table.degree+1)) :
    (column p t i).value l xs d a = HayateTerminalLeaf.value t (aggregate p l d xs a) i := by
  simp only [column,HayateTerminalLeaf.value]
  cases t.linear
  · exact direct_value _
  · exact linear_value _

def Equation (spec : Fin (j+1) → Spec s) (values : Fin s → K) (out : HayateGkr.Output j n) :=
  ∀ i, out.tree.values i = (out.coins i).2 +
    WhirAuxLinear.combine (HayateTerminalLeaf.value (spec i) values) (out.coins i).1

end Feedback

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
