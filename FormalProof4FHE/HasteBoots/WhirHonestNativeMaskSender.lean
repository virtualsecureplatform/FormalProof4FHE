module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSend

@[expose] public section
/-! Run the concrete sender on the selected job with the same fixed public decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSender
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

def fromJob (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World) :=
  WhirHonestNativeMaskSend.send t x y c d e l r a first second bs v u w
    (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) rs i mask

def send := fromJob t x y c d e l r a first second v u w rs i mask (value S w) J

theorem atJob (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (ok : WhirHonestNativeMaskResult.Output t x y c d e l r a first second v u w bs j)
    (q : Request) (eq : fromJob t x y c d e l r a first second v u w rs i mask bs j = some q) :
    accepted P D 9 q w :=
  WhirHonestNativeMaskSend.correct t x y c d e l r a first second bs v u w
    (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) rs i mask ok q eq

theorem correct (ok : WhirHonestNativeMaskResult.Conditional t x y c d e l r a first second v u w)
    (q : Request) (eq : send t x y c d e l r a first second v u w rs i mask = some q) :
    accepted P D 9 q w :=
  atJob t x y c d e l r a first second v u w rs i mask (value S w) J ok q eq
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSender
