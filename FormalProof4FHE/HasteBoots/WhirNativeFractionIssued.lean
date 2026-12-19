module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionIssue

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionIssued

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

open WhirNativeFractionIssue (Output current history choose reached selector)
variable (o : Output v) {ls : Log}
local notation "Guard" => guarded v rs
local notation "Rest" => rest R Y rs
local notation "P" => start R Y

theorem phasesAt (hp : Positions Recipe0 o.1.1 o.2.1) (hit : Run w Guard o ls) :
    let ys := (exec (current v o hp) w).2
    exec Rest w = ((ls,ys),ls ++ ys) := by
  have ok : Run w (generateFor v rs) o ls :=
    ((WhirHonestGuardedProducer.exact_run _ _ _ _ _ _ _ _ _ _).mp hit).1
  have h := history t x y v rs ok
  dsimp only at h
  rw [choose t x y v rs o hp,reached t x y v rs o hp] at h
  exact h

theorem stages (hp : Positions Recipe0 o.1.1 o.2.1) (hit : Run w Guard o ls) :
    (exec Rest w).2 = ls ++ (exec (current v o hp) w).2 :=
  congrArg Prod.snd (phasesAt t x y v rs o hp hit)

theorem positions (hit : Run w Guard o ls) : Positions Recipe0 o.1.1 o.2.1 := by
  have good := WhirHonestChainPosition.pair _ _ _ _ _ _ _ _ _ hit
  exact ⟨good.1,good.2⟩

theorem exactRecord (issued : value P w = rs) (hit : Run w Guard o ls)
    (hp : Positions Recipe0 o.1.1 o.2.1) :
    value (issue R Y) w = codec.encode (pack rs) ++ replies Guard (shared w) ++
      replies (current v o hp) (shared w) ∧
    cost (issue R Y) w = cost P w + cost Guard w + cost (current v o hp) w :=
  bundled P (rest R Y) Guard (current v o hp) issued (stages t x y v rs o hp hit)
    (congrArg Prod.snd hit) rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionIssued
