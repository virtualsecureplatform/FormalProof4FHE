module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionCapture
public import FormalProof4FHE.HasteBoots.WhirHonestNativeInitial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionIssue

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestFourRoots (Roots)
open WhirHonestPhaseReplay (Log log replay recorded collect exec)
open WhirHonestQueryPhases (capture derive)
open WhirHonestQuerySchedule (Job stage)
open WhirHonestNativeRecord (codec pack emit)
open WhirHonestNativeReplies (record replies bytesOf)
open WhirSharedMachine (shared)
open WhirPreludeReplay (observe observed)
open WhirHonestAdaptivePlan (value cost)
open WhirFixedAssignment (Fixed)
open OracleProgram (Program)
noncomputable section
variable {A B C : Type} {w : World}

open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativeRecord (start rest issue)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQueryPhases (task)
open WhirHonestCompleteCollect (base)
open WhirHonestNativeChoose (generateFor)
open WhirHonestNativeInitial (guarded)
open WhirHonestRetarget (Positions recipe)
open WhirHonestQuerySchedule (build)
open WhirHonestLoop (Run)
open WhirNativeFractionCapture (phases bundled)
variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (rs : Roots)
local notation "R" => setup t x y v
local notation "Y" => ready t x y v
local notation "I" => base R Y
local notation "F" => fixed I
local notation "Recipe0" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed v)

abbrev Output := WhirHonestDenominatorPair.Pair v.c.br v.c.ks v.c.n v.c.m

def selector (x0 : Option (Output v)) :=
  build F (plans I) (space I) (task F (plans I) (R).fields rs) x0

theorem history {o : Output v} {log0 : Log} (hit : Run w (generateFor v rs) o log0) :
    let ys := (exec (stage F (selector t x y v rs (some o))) w).2
    exec (rest R Y rs) w = ((log0,ys),log0 ++ ys) :=
  phases (generateFor v rs) (selector t x y v rs) hit

variable (o : Output v)

def selected (hp : Positions Recipe0 o.1.1 o.2.1) : Job F :=
  ⟨rs 0,plans I (rs 0),(R).fields rs,o.1.1,o.2.1,hp,space I (rs 0)⟩

theorem choose (hp : Positions Recipe0 o.1.1 o.2.1) :
    selector t x y v rs (some o) = selected t x y v rs o hp := by
  unfold selector build
  dsimp only
  split
  · rfl
  next bad => exact (bad hp).elim

def current (hp : Positions Recipe0 o.1.1 o.2.1) :=
  let u := recipe Recipe0 o.1.1 o.2.1 hp
  WhirHonestStagePair.both v.c.d v.c.fuel v.aux u.br u.ks

theorem reached (hp : Positions Recipe0 o.1.1 o.2.1) :
    (exec (stage F (selected t x y v rs o hp)) w).2 = (exec (current v o hp) w).2 := by
  change (exec (WhirHonestPackageSampler.generate v.c.d v.c.fuel v.aux
      (recipe Recipe0 o.1.1 o.2.1 hp)) w).2 = _
  unfold WhirHonestPackageSampler.generate WhirForkExecution.next exec current
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  dsimp only
  split <;> simp only [OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionIssue
