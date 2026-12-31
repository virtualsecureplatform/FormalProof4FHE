module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBodies
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveExecuted

@[expose] public section
/-! Read the projected parameters, geometry, context and lift row count through the release helper bodies. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
namespace Raw
variable {X H : Type}
def leaf (body : Body) : Code X Unit :=
  ⟨body,fun _ => .empty,fun _ _ _ => none⟩

def atArg (x : Cell X) : Site X Unit := ⟨0,[(1,x)],()⟩

variable (a : Job X)

theorem width_read :
    (leaf width).normal (atArg a.params) = some (.word a.width,()) :=
  Code.normal_iff.mpr ⟨1,rfl⟩

theorem logical_read :
    (leaf numVars).normal (atArg a.params) = some (.word a.logical,()) :=
  Code.normal_iff.mpr ⟨1,rfl⟩

theorem context_read :
    (leaf storedContext).normal (atArg a.params) = some (Deferred.ok a.context,()) := by
  apply Code.normal_iff.mpr
  refine ⟨1,?_⟩
  apply congrArg (fun f : ℕ → Cell X => Progress.returned (.data 0 f) ())
  funext i
  cases i <;> rfl

def innerAt (v : Cell X) := {a with inner := v}

theorem plain_read (f : ℕ → Cell X) :
    (leaf liftParameters).normal (atArg (innerAt a (.data 0 f)).geometry) =
      some (.absent,()) := by
  apply Code.normal_iff.mpr
  refine ⟨2,?_⟩
  apply congrArg (fun f : ℕ → Cell X => Progress.returned (.data 0 f) ())
  funext i
  cases i <;> rfl

theorem lifted_read (f : ℕ → Cell X) :
    (leaf liftParameters).normal (atArg (innerAt a (.present (.data 0 f))).geometry) =
      some (.present (.data 0 f),()) := by
  apply Code.normal_iff.mpr
  refine ⟨2,?_⟩
  apply congrArg (fun f : ℕ → Cell X => Progress.returned (.data 1 f) ())
  funext i
  cases i <;> rfl

def numberAt (closure arg : Cell X) : Site X Unit :=
  ⟨0,[(1,closure),(2,Deferred.ok arg)],()⟩

theorem number_read (closure : Cell X) (f : ℕ → Cell X) :
    (leaf numRows).normal (numberAt closure (.data 0 f)) = some (f 2,()) :=
  Code.normal_iff.mpr ⟨1,rfl⟩

end Raw

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
