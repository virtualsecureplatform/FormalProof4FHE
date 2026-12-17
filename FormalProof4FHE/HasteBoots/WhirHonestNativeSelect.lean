module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeInitial

@[expose] public section
/-! Choose both stage headers by monitoring the initial producer. Failure
has a total fallback which cannot be used on a sampled run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSelect
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start)
open WhirHonestFourRoots (Roots)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)

open WhirHonestNativeInitial (guarded native roots)
open WhirHonestNativeHeaders (captured prepare)
open WhirHonestCompleteCoverage (finished branch)
open WhirHonestCompleteCollect (sampled)
open WhirLookupRegistration (monitor monitored)
open WhirHonestLoop (Run)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "B" => build c d e l r a first second
local notation "Q" => setup t x y B
local notation "yes" => ready t x y B

def choose (rs : Roots) : Program (Input × Input) :=
  monitor (guarded B rs) fun obs out =>
    (out.map fun pair => captured c d e l r a first second rs pair.1.1 pair.2.1 obs).getD ([],[])

local notation "C" => choose c d e l r a first second
def select := OracleProgram.bind (start Q yes) C
local notation "S" => select t x y c d e l r a first second
local notation "setHeads" => withHeads c d e l r a first second

theorem matchesRun (rs : Roots) (w : World)
    (done : finished w ⟨_,guarded B rs⟩) :
    value (prepare c d e l r a first second rs) w = some (setHeads (value (C rs) w)) := by
  obtain ⟨out,obs,h⟩ := done
  change Run w (guarded B rs) out obs at h
  unfold Run at h
  have hh := WhirHonestNativeHeaders.emitted c d e l r a first second rs
    out.1.1 out.2.1 obs w out.1.2 out.2.2 h
  unfold Run at hh
  unfold value choose
  rw [hh,monitored,h]
  rfl

theorem emitted (w : World) (hit : sampled Q yes w) :
    value (prepare c d e l r a first second
      (value (start (setup t x y (setHeads (value S w))) (ready t x y (setHeads (value S w)))) w)) w =
    some (setHeads (value S w)) := by
  have done := branch Q yes w WhirHonestRecipeSelection.single hit
  rw [native] at done
  rw [roots,select,WhirHonestAdaptivePlan.result]
  exact matchesRun c d e l r a first second _ w done

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSelect
