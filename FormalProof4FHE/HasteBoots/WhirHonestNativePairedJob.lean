module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedCheck

@[expose] public section
/-! Joint prelude and both compact checks on the same random oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedJob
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

private theorem merge {s t' : WhirLookupRegistration.Setup} {n m pl pk : ℕ}
    {left : WhirStageReader.Spec pl 186} {right : WhirStageReader.Spec pk 25}
    (p : WhirStageReader.Package left right s t' n m 11)
    (bl : Packet) (dr : WhirHonestNativeSwitchPacket.Packet)
    (eq : (bl,dr) = (WhirHonestNativePairedWire.left p a,WhirHonestNativePairedWire.right p a))
    (hb : Pass t x y c.lc c.profile (bits c.pow18) c.first v w bl)
    (hd : WhirHonestNativeSwitchPacket.Pass t x y c.rc c.profile (bits c.pow18) c.second 9 u dr w) :
    WhirHonestNativePairedCheck.Verified t x y c w p a v u := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact WhirHonestNativePairedCheck.verified t x y c w p a v u hb hd

def Together (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World) :=
    WhirHonestNativePairedCheck.Verified t x y c w
      (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
        (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) a v u

private theorem fromJob (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (bl : Packet) (dr : WhirHonestNativeSwitchPacket.Packet)
    (eq : (bl,dr) = (WhirHonestNativeMineSelect.extract t x y c d e l r a first second v u bs j,
      WhirHonestNativeSwitchSelect.extract t x y c d e l r a first second v u bs j))
    (hb : Pass t x y c.lc c.profile (bits c.pow18) c.first v w bl)
    (hd : WhirHonestNativeSwitchPacket.Pass t x y c.rc c.profile (bits c.pow18) c.second 9 u dr w) :
    Together t x y c d e l r a first second v u w bs j := by
  unfold Together
  let q := withHeads c d e L H a first second bs
  let f := fixed (base (setup t x y q) (ready t x y q))
  exact merge t x y c a v u w (package f j.1 j.2) bl dr eq hb hd

def Combined := Together t x y c d e l r a first second v u w (value S w) J

theorem checked (h : WhirHonestNativePairedRun.Both t x y c d e l r a first second v u w) :
    Combined t x y c d e l r a first second v u w := by
  unfold Combined
  exact fromJob t x y c d e l r a first second v u w (value S w) J
    (value (WhirHonestNativeMineSelect.pick t x y c d e l r a first second v u) w)
    (value (WhirHonestNativeSwitchSelect.pick t x y c d e l r a first second v u) w)
    (WhirHonestNativeSwitchSelect.paired t x y c d e l r a first second v u w)
    h.rotation h.switching
end
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedJob
