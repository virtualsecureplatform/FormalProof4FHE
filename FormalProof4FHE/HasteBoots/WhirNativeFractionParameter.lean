module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionStageViewPair
public import FormalProof4FHE.HasteBoots.WhirHonestNativePacked
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBlinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionParameter

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirStageExecution (Trace coefficients)
open WhirStageReader (Spec Message)
open WhirStageWire (rowFrame crossFrame)
open WhirHonestPayload (Source values cross)
open WhirHonestStageSampler (Plan generate rhs)
open WhirHonestLoop (Run)
open WhirOtp (Memory)
open WhirGamma (firstTag secondTag)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirHonestPhaseReplay (exec Log)
open WhirForkExecution (Check scalar next)
open WhirGoldFour (K)
noncomputable section
variable {r : ℕ} (pr : Digest) (a : Memory)

open WhirHonestNativeBook (Allocation cfg source)
open WhirHonestNativeBlinding (Blinding suffix)
open WhirStageRows (Query)
open WhirJointSource (Values)
open WhirNativeFractionStageView (program)

abbrev Points := Fin (0+1) → Fin 1 → Query 0

variable (b : Allocation r) (q : Query 0) (xs : Values r) (blind : Blinding r) (head : Input)
    (f : Points)

def book : Spec 0 r :=
  let old := cfg b q
  {old with headBytes := head.length, book := {old.book with parts := fun j =>
    {old.book.parts j with query := f j}}}

def plan : Plan (book b q head f) :=
  let v := source b q xs
  ⟨⟨v.v,v.mode,v.layout,v.upper,v.flags,v.unused,v.extra⟩,
    head,fun _ _ => [],suffix blind,rfl,fun _ _ => rfl⟩

def fixed : Plan {cfg b q with headBytes := head.length} :=
  ⟨source b q xs,head,fun _ _ => [],suffix blind,rfl,fun _ _ => rfl⟩

theorem replace (point : Query 0) (h : ∀ j i, f j i = point) :
    program pr a (plan b q xs blind head f) = program pr a (fixed b point xs blind head) := by
  have eq : f = fun _ _ => point := funext (fun j => funext (h j))
  rw [eq]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionParameter
