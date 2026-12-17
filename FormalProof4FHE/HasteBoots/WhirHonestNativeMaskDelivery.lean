module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskComplete
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedJob

@[expose] public section
/-! Fill the native request from the very same job used for the two opening checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskDelivery
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMinePlan (Packet)
open WhirHonestNativeMineBound (Ready)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeCoverage (replay)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeTaped (package Recorded)
open WhirLookupRegistration (monitor monitored)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r
local notation "S" => select t x y c d e L H a first second
open WhirHonestNativeMineBound (Pass)
open WhirMainStages (bits)

variable (w : World)
local notation "U" => withHeads c d e L H a first second (value S w)
local notation "F" => fixed (base (setup t x y U) (ready t x y U))
local notation "J" => value (replay (setup t x y U) (ready t x y U)) w

def Output (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World) :=
    WhirHonestNativeMaskComplete.Delivered t x y c d e l r a first second bs v u w
      (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
        (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2)

theorem transfer (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (choice : bs = value S w)
    (sample : sampled (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)) w)
    (same : j = value (replay (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs))) w)
    (hit : WhirHonestNativePairedJob.Together t x y c d e l r a first second v u w bs j) :
    Output t x y c d e l r a first second v u w bs j := by
  let q := withHeads c d e L H a first second bs
  let f := fixed (base (setup t x y q) (ready t x y q))
  exact WhirHonestNativeMaskComplete.deliver t x y c d e l r a first second bs v u w
    (package f j.1 j.2) choice sample
      (WhirHonestNativeMaskCase.original w (setup t x y q) (ready t x y q)
        (settings t x y q) sample j same).symm hit

def Delivered := Output t x y c d e l r a first second v u w (value S w) J

theorem sent (sample : sampled (setup t x y U) (ready t x y U) w)
    (h : WhirHonestNativePairedJob.Combined t x y c d e l r a first second v u w) :
    Delivered t x y c d e l r a first second v u w :=
  transfer t x y c d e l r a first second v u w (value S w) J rfl sample rfl h
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskDelivery
