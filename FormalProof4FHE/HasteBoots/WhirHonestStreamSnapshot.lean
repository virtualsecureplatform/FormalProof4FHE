module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEntries

@[expose] public section
/-! The sampled verifier depends only on the chosen entry, including both fallback cases. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSnapshot
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open WhirHonestStreamEntries
open WhirHonestQuerySchedule (Job build chosen)
open WhirHonestJointHistory (produce)
open WhirHonestDenominatorPair (Pair)

structure Snapshot where
  u : Fixed
  x : InputPlan u
  fits : ∀ d, WhirHonestRegistryPlacement.Within u d x.base
  key : Digest
  header : Fields u.base.index u.base.k

def snap (u : Fixed) (j : Job u) : Snapshot :=
  ⟨WhirHonestQuerySchedule.fixed u j,WhirHonestQuerySchedule.plan u j,fun _ => ⟨le_rfl,le_rfl⟩,j.key,j.h⟩

variable (s : Schema) (r t : Digest → Entry s) (a : Advice) (l : Layout)
    (f : Roots → Fields s.c.index s.c.k) (w : World)

def picked (v : Task s) (out : Option (Pair s.c.br s.c.ks s.c.n s.c.m)) :=
  snap (base s r) (build (base s r) (plan s r) (room s r) v out)

private theorem single (v : Task s) (out : Option (Pair s.c.br s.c.ks s.c.n s.c.m)) :
    picked s r v out = picked s (fun _ => r (v.roots 0)) v out := by
  unfold picked build
  cases out with
  | none => rfl
  | some o =>
    dsimp only
    split <;> split
    · rfl
    · rename_i h hn
      exact (hn h).elim
    · rename_i hn h
      exact (hn h).elim
    · rfl

def actual :=
  let v := task s r f (value (initial s r a l) w)
  picked s r v (value (produce s.c.d s.c.fuel v) w)

theorem chosen_eq :
    snap (base s r) (chosen (base s r) (plan s r) (room s r) a.aux l f w) =
      actual s r a l f w := by
  unfold chosen WhirHonestQuerySchedule.task WhirHonestAdaptivePlan.pick
    WhirHonestFixedSampling.program
  simp only [result]
  rfl

private theorem taskRoots (rs : Roots) : (task s r f rs).roots = rs := rfl

theorem same (h : r (value (first s a l) w) = t (value (first s a l) w)) :
    actual s r a l f w = actual s t a l f w := by
  have e : r (value (initial s t a l) w 0) = t (value (initial s t a l) w 0) := by
    rw [digest,h]
  unfold actual
  dsimp only
  rw [rootsEq s r t a l w h,taskEq s r t f _ e,single,single s t]
  rw [taskRoots,e]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSnapshot
