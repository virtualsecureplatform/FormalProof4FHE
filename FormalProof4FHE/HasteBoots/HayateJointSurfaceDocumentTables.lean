module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReportDisplay

@[expose] public section
/-! Build both multiplicity slots and compile the public lookup routes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateLocations (Version count keyCount)
open HayateMultiplicity (Counts Provided fill)
open HayateMultiplicity renaming Valid → CountsValid, codec → countsCodec
open HayateLookupSources (rotationPlan switchingPlan)
open HayateBundles (Tuple)
open HayatePayload (Stream message atSlot)
open HayateProductTree renaming Path → TreePath
open HayateRegistry (Registry)
open HayateLookupRoutes (Routes)
open HayateLookupRequests (Spec)
open HayateStack (roundOuter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {v : Version} {r d g n k e j s : ℕ}

namespace Documents

/-- Material shared between the two lookup circuits. The validity tests
are integer range, vector length and sum checks on the supplied counts. -/
structure Tables (v : Version) (k e : ℕ) where
  main : Counts 18
  key : Counts 13
  rotation : CountsValid (rotationPlan v k e) (20+e+1) main
  switching : CountsValid (switchingPlan v k e) (10+e+1) key
  mainPath : TreePath 18 (20+e)
  keyPath : TreePath 13 (10+e)
  height : 20+e+1 ≤ 31

namespace Tables
variable (t : Tables v k e)

def page : Stream :=
  [message "canonical mult-gkr multiplicities v1"
    ((countsCodec (rotationPlan v k e).fits).encode t.main),
   message "canonical mult-gkr multiplicities v1"
    ((countsCodec (switchingPlan v k e).fits).encode t.key)]

theorem rotation_read :
    Provided (rotationPlan v k e) t.page 0 (fill _ _ t.main t.rotation) := by
  refine ⟨t.main,?_,t.rotation,rfl⟩
  simp only [page,atSlot,HayatePayload.fields,message,List.filterMap_cons,
    List.filterMap_nil,and_self,ite_true]
  rfl

theorem switching_read :
    Provided (switchingPlan v k e) t.page 1 (fill _ _ t.key t.switching) := by
  refine ⟨t.key,?_,t.switching,rfl⟩
  simp only [page,atSlot,HayatePayload.fields,message,List.filterMap_cons,
    List.filterMap_nil,and_self,ite_true]
  rfl

end Tables

/-- Compile the physical columns and addresses from the public routes.
The width, height and product-tree path are fixed before the first draw. -/
def compile (spec : Fin (j+1) → Spec s) (routes : Routes s g r) (l : HayateStack.Layout)
    (fit : l.split + l.gates ≤ n+1) (split : d ≤ n+1-l.gates)
    (p : HayateMultiplicity.Plan (Tuple r) (j+1) (j+1)) (eq : HayateLookupRequests.plan spec (routes.sources d l) p.fits = p)
    (m : Counts (j+1)) (valid : CountsValid p (n+1) m) (path : TreePath (j+1) n)
    (width : j+1 ≤ 18) (height : n+1 ≤ 31) : Registry r d g j n :=
  HayateLookupBackend.compile spec routes l p.fits
    ⟨fill p _ m valid,path,width,height⟩ fit split m (by rw [eq]; exact valid)

theorem tasks (spec : Fin (j+1) → Spec s) (routes : Routes s g r) (l : HayateStack.Layout)
    (fit : l.split + l.gates ≤ n+1) (split : d ≤ n+1-l.gates)
    (p : HayateMultiplicity.Plan (Tuple r) (j+1) (j+1)) (eq : HayateLookupRequests.plan spec (routes.sources d l) p.fits = p)
    (m : Counts (j+1)) (valid : CountsValid p (n+1) m) (path : TreePath (j+1) n)
    (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    (compile spec routes l fit split p eq m valid path width height).data.tasks =
      fill p _ m valid := by
  let small := p.fits
  have matchPlan : HayateLookupRequests.plan spec (routes.sources d l) small = p := eq
  clear_value small
  subst p
  exact HayateLookupBackend.tasks spec routes l _ _ fit split m valid

end Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
