module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceAccepted
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirPbsRows (Ciphertext)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestRetarget (Positions)
open WhirNativeFractionIssue (Output selected current)
open WhirHonestLoop (Run)
open WhirHonestRegistryReplay (key)
open WhirHonestCompiledWriter (commitments)
open WhirHonestFixedSampling (bl dr)
open WhirFixedAssignment (compiled Fixed)
open WhirHonestStageRegistry (Ready)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRecipeSelection (FirstOnly)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
noncomputable section

private theorem executed {p : OracleProgram.Program Roots} {w : World} {rs : Roots}
    (eq : (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 = rs) :
    value p w = rs := eq

/-- The issued record contains the four commitments for the recipe
selected by its first root. -/
theorem binding {S T : Type} {q g : ℕ} (a : Auxiliary S T q g) (l : Layout)
    (u : Fixed) (x : Digest → InputPlan u) (w : World) (rs : Roots) (first : FirstOnly l)
    (issued : value (WhirHonestQueryPhases.initial u x a l) w = rs) :
    rs 0 = key a l u w ∧ commitments u (x (rs 0)) w a l = rs := by
  have read : rs = WhirHonestRootSchedule.chosen a l (compiled u) u.aux (bl u x) (dr u x) w :=
    issued.symm.trans (executed (WhirHonestRootSchedule.exact_run a l (compiled u) u.aux
      (bl u x) (dr u x) w first).1)
  have eq : rs 0 = key a l u w := (congrFun read 0).trans
    (WhirHonestRootSchedule.root a l (compiled u) u.aux (bl u x) (dr u x) w first)
  refine ⟨eq,?_⟩
  rw [eq]
  exact read.symm

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (w : World)
    (rs : Roots) (o : Output v) {ls : List NativeTranscript.Observation}
local notation "R" => setup t x y v
local notation "Y" => ready t x y v
local notation "I" => base R Y
local notation "F" => fixed I
local notation "J" => chosen R Y w
local notation "Seed" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed v)
local notation "Pos" => Positions Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))

set_option maxHeartbeats 140000 in
theorem accepted (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) (hp : Pos)
    (success : ∃ msgs log, Run w (current v o hp) msgs log) : sampled R Y w := by
  obtain ⟨same,roots⟩ := binding (R).advice.aux (R).layout F (plans I) w rs
    (settings t x y v).first issued
  unfold sampled
  rw [WhirNativeFractionSender.chosenAt t x y v w rs o issued hit hp]
  refine ⟨same,rfl,congrArg (R).fields roots.symm,?_,o.1.2,o.2.2,ls,?_⟩
  · unfold current at success
    exact (WhirHonestStagePair.succeeds _ _ _ _ _).mp success
  · intro attempts pos
    change Run w (WhirHonestGuardedProducer.checked v.c.d v.c.fuel attempts v.aux
      Seed v.fields (commitments F (plans I (rs 0)) w (R).advice.aux (R).layout)
      (Seed).base.job.layout.plan.left (Seed).base.job.layout.plan.right) o ls
    rw [roots]
    exact WhirHonestRetryExtension.guarded v.c.d v.c.fuel (show 1 ≤ attempts from pos)
      v.aux Seed v.fields rs _ _ hit

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceAccepted
