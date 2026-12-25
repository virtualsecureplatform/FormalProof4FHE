module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPublic
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteInstalled

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstalled

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan Output)
open WhirHonestRegistryPlacement (install Within)
open WhirNativeFractionEmptyGates (compiledGates noProducts)
open WhirPbsCompiler (compile)
open WhirPbsHonest (honest)
open WhirHonestTemplate (template)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestStageRegistry (entry)
open WhirHonestRegistryReplay (key)
open WhirHonestReaderFixed (recipe plans)
open WhirHonestReaderTape (recorded)
open WhirHonestPackageSampler (left right)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World)

def Blank (d : Digest) := (compile u.claim (honest u.claim u.aux (u.wiring d))).mul.length = 0

theorem selectedGates (d : Digest) (pkg : Output u) (room : Within u d pkg)
    (empty : Blank u d) :
    (template (compiled (install u d pkg room)) d).gates = compiledGates pkg.job.layout.plan := by
  let v := install u d pkg room
  let a := v.base.reg.template d
  have eq : a = pkg := (WhirHonestRegistryUpdate.template u.base.reg pkg d d).trans
    (ite_eq_left rfl)
  let c := compile v.claim (honest v.claim v.aux (v.wiring d))
  have e := noProducts a.job a.space c (v.room d) empty
  exact e.trans (congrArg (fun b : Output u => compiledGates b.job.layout.plan) eq)

variable (x : InputPlan u) (t : World)
local notation "Y" => recipe t u x
local notation "E" => entry u.base.d u.base.fuel u.aux w

theorem transported : (E Y).job.layout.plan = (E x).job.layout.plan := by
  let f := fun a b => WhirHonestPackageWriter.plan u.aux x.base a b x.flags
  exact congrArg₂ f (plans t u x).1 (plans t u x).2

variable (j : Job u)
local notation "F" => fixed u j
local notation "P" => plan u j
local notation "T" => recorded F P w
local notation "A" => target aux l u w j
local notation "K" => key aux l u w

theorem senderGates (empty : Blank u j.key) :
    (template (compiled A) K).gates = compiledGates (E P).job.layout.plan := by
  let f := WhirHonestReaderFixed.fixed T F
  let y := recipe T F P
  have h := selectedGates f (key aux l f w) (E y) ⟨le_rfl,le_rfl⟩ empty
  exact h.trans (congrArg compiledGates (transported F w P T))

theorem senderPlans :
    left (selected u w j) = left P ∧ right (selected u w j) = right P :=
  plans T F P

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstalled
