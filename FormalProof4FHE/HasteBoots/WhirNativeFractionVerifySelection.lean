module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyRecorded
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifySelection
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
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r
local notation "S" => select t x y c d e L H a first second

variable (w : World)
local notation "U" => withHeads c d e L H a first second (value S w)
local notation "J" => value (replay (setup t x y U) (ready t x y U)) w

variable (rs : Roots) (i : Fin 32265) (mask : ℕ → K)
local notation "D" => publicDecoder t x y c d e L H a first second
local notation "P" => profile (WhirHonestNativeSeed.Recipe.c (build c d e L H a first second))

open WhirHonestNativeMaskSender (send)
open WhirHonestNativeMaskSend (submit)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeMaskOnline (Connected)
open WhirHonestNativeMaskRequest (configured)
open WhirHonestNativeBoundPlan (recordHeader)
local notation "Hdr" => recordHeader t x y U rs i w

open WhirHonestNativeMaskSender (fromJob)
open WhirHonestNativeMaskOnline (Output)
set_option maxHeartbeats 94000 in
theorem atSelection (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (links : Output t x y c d e l r a first second v u w bs j) (q : Request)
    (sent : fromJob t x y c d e l r a first second v u w rs i mask bs j = some q) :
    ∃ f g b₀ k,
      let r₀ := configured c d e L H a first second bs f g b₀ k
      let hd := recordHeader t x y (withHeads c d e L H a first second bs) rs i w
      submit t x y r₀ w hd mask = some q ∧
      ∀ wire, Linked D w (fill (setup t x y r₀) hd wire) wire := by
  unfold Output at links
  unfold fromJob at sent
  exact WhirNativeFractionVerifyRecorded.recorded t x y c d e l r a first second
    bs v u w (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) rs i mask links q sent

set_option maxHeartbeats 81000 in
theorem selected (links : Connected t x y c d e l r a first second v u w)
    (q : Request)
    (sent : send t x y c d e l r a first second v u w rs i mask = some q) :
    ∃ f g j k,
      let r₀ := configured c d e L H a first second (value S w) f g j k
      submit t x y r₀ w Hdr mask = some q ∧
      ∀ wire, Linked D w (fill (setup t x y r₀) Hdr wire) wire :=
  atSelection t x y c d e l r a first second v u w rs i mask (value S w) J links q sent

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifySelection
