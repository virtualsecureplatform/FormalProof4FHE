module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSend

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSender
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeCoverage (replay)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeTaped (package)
open WhirHonestNativeResult (Roots)
open WhirHonestNativeConfig (build)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestParentChecked (accepted)
open WhirHonestStreamProfile (profile)
open WhirHonestStreamDesign (Request)
open WhirGoldFour (K)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r
local notation "S" => select t x y c d e L H a first second

open WhirNativeFractionObserveSubmit (FixedRequest)

theorem held {f : World → A} (hf : Stable f) {g : A → World → Option Request}
    (hg : ∀ a, FixedRequest (g a)) : FixedRequest (fun w => g (f w) w) := by
  intro w
  filter_upwards [hf w,hg (f w) w] with q eq other
  exact (congrArg (fun a => g a q) eq).trans other

open WhirHonestNativeMaskSender (fromJob send)
open WhirNativeFractionObserveSend (sent)
variable (rs : Roots) (i : Fin 32265) (mask : ℕ → K)

set_option maxRecDepth 4096 in
theorem forHeads (bs : Input × Input) :
    FixedRequest (fun w => fromJob t x y c d e l r a first second v u w rs i mask bs
      (value (replay (setup t x y (withHeads c d e L H a first second bs))
        (ready t x y (withHeads c d e L H a first second bs))) w)) := by
  have job := program (replay (setup t x y (withHeads c d e L H a first second bs))
    (ready t x y (withHeads c d e L H a first second bs)))
  refine held job (g := fun j w => fromJob t x y c d e l r a first second v u w rs i mask bs j) ?_
  intro j
  unfold fromJob
  exact sent t x y c d e l r a first second bs v u _ rs i mask

set_option maxRecDepth 4096 in
theorem sender :
    FixedRequest (fun w => send t x y c d e l r a first second v u w rs i mask) := by
  exact held (program S)
    (g := fun bs w => fromJob t x y c d e l r a first second v u w rs i mask bs
      (value (replay (setup t x y (withHeads c d e L H a first second bs))
        (ready t x y (withHeads c d e L H a first second bs))) w))
    (forHeads t x y c d e l r a first second v u rs i mask)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSender
