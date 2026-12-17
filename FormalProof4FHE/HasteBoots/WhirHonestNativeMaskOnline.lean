module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAccept
public import FormalProof4FHE.HasteBoots.WhirHonestNativeShared
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskDelivery

@[expose] public section
/-! Use the recorded decoder result and the populated request in the same world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskOnline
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
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeTaped (package)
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
local notation "F" => fixed (base (setup t x y U) (ready t x y U))
local notation "J" => value (replay (setup t x y U) (ready t x y U)) w

def Output (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World) :=
    WhirHonestNativeMaskBound.Connected t x y c d e l r a first second bs v u w
      (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
        (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2)

theorem transfer (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (issued : WhirHonestNativeMaskBound.Emitted t x y c d e l r a first second bs v u w)
    (sample : sampled (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)) w)
    (done : WhirHonestNativeMaskDelivery.Output t x y c d e l r a first second v u w bs j) :
    Output t x y c d e l r a first second v u w bs j :=
  WhirHonestNativeMaskBound.all t x y c d e l r a first second bs v u w
    (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) issued sample done

def Connected := Output t x y c d e l r a first second v u w (value S w) J

theorem linked (hit : WhirHonestNativeShared.Success t x y c d e L H a first second w)
    (done : WhirHonestNativeMaskDelivery.Delivered t x y c d e l r a first second v u w) :
    Connected t x y c d e l r a first second v u w :=
  transfer t x y c d e l r a first second v u w (value S w) J hit.header hit.sample done
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskOnline
