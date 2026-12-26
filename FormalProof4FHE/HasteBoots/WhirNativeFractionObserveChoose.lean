module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveIssue

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChoose
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestAdaptivePlan (pick)
open WhirHonestQuerySchedule (chosen task build)
open WhirHonestJointHistory (produce)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem taskValue : Stable (task u recipes aux l fields) := by
  intro w
  exact program (pick aux l u recipes fields) w

theorem choice : Stable (chosen u recipes space aux l fields) := by
  intro w
  have a := taskValue u recipes aux l fields w
  have b := program (produce u.base.d u.base.fuel (task u recipes aux l fields w)) w
  filter_upwards [a,b] with v eq res
  simp only [chosen,eq,res]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChoose
