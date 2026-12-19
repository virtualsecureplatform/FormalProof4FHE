module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionParameter

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPoint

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

open WhirHonestNativeProjection (Projection query)
open WhirHonestNativeAllocation (equations gates)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Column)
open WhirLookupLayout (Req)
open WhirLookupRegistration (Setup)
open WhirHonestNativePacked (Storage Words Consistent stageFrom installed)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeBlinding (install)
open WhirHonestNativeStage (branch input)
open WhirNativeFractionParameter (Points fixed plan)
open WhirHonestRequery (stage replacement registered)
variable {s : Setup} (p : Projection s r) (c : Chain s equations gates)
    (cols : Req s.keys → Column (Fin p.slots)) (x : Words p c) (v : Storage p c x)
    (same : Consistent p c x)
    (ok : ∀ b k i, WhirHonestColumns.entry (x b k) (cols i) ∈ (s.keys.get i).table)
    (blind : Blinding r) (head : Input) (fresh : Chain s equations gates)
local notation "U" => attach (install blind (stageFrom p c cols x v same ok)) head
local notation "B" => branch U

/-- Every native stage has a single query position. Even if table roots
repeat, the first bank slot has a representative covering that position. -/
theorem unique :
    ∀ j i, (show Points from replacement B fresh) j i = query p fresh := by
  let bank := (installed p cols).bank
  let i0 : WhirUsedSources.Id bank := ⟨0,p.nonempty⟩
  let rep : WhirLiftSource.Rep (installed p cols) :=
    ⟨WhirUsedSources.rep bank i0,WhirUsedSources.fixed bank i0⟩
  intro j i
  have h := registered B fresh rep
  have eq : j = 0 := Fin.ext (by omega)
  have eq' : i = 0 := Subsingleton.elim _ _
  rw [eq,eq']
  exact h

theorem retarget :
    program pr a (stage B fresh (input U)) =
      program pr a (fixed p.alloc (query p fresh) v.values blind head) := by
  exact WhirNativeFractionParameter.replace pr a p.alloc (query p c) v.values blind head
    (replacement B fresh) (query p fresh) (unique p c cols x v same ok blind head fresh)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPoint
