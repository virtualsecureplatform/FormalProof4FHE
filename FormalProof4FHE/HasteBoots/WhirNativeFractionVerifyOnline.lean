module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyAdmitted
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskOnline
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentEvent

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyOnline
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

open MeasureTheory
open WhirHonestMining (Good)
open WhirHonestNativeShared (Success)
open WhirHonestNativePairedRun (Clean risk)


open WhirNativeFractionSentEvent (ReadyAt)
open WhirHonestNativeRegistry (smallRows)
open WhirHonestNativeMaskOnline (Connected)

def Online (w : World) :=
  ReadyAt t x y c d e l r a first second v u w ∧
  Connected t x y c d e l r a first second v u w

/-- Both the prelude for any candidate response and the honest proof
use the same draws. Charge the prelude and the mining event just once. -/
theorem onlineBound (ld : l.source.src.v = rows t x y) (rd : r.source.src.v = smallRows t x y)
    (plain : v.rows = 0) :
    law {w | ¬ Online t x y c d e l r a first second v u w} ≤ 1 / 2^128 := by
  let conf := WhirHonestNativeConfig.build c d e L H a first second
  let req := setup t x y conf
  let ok := ready t x y conf
  have limit := WhirHonestNativePairedPrice.total
    (WhirHonestNativeSample.publicPlan req ok t x y) req ok WhirHonestLayout.standalone
    (WhirHonestNativeRun.calibrated t x y conf) rfl
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (WhirHonestNativeShared.raw t x y c d e L H a first second)
      (risk t x y c d e l r a first second v u)).trans limit))
  intro w bad
  by_cases hit : Success t x y c d e L H a first second w
  · refine Or.inr (fun safe => bad ⟨⟨hit.sample,safe.2.2.2⟩,?_⟩)
    have ok := WhirHonestNativePairedRun.verified t x y c d e l r a first second v u
      ld rd plain w hit safe
    have pair := WhirHonestNativePairedJob.checked t x y c d e l r a first second v u w ok
    have done := WhirHonestNativeMaskDelivery.sent t x y c d e l r a first second v u w hit.sample pair
    exact WhirHonestNativeMaskOnline.linked t x y c d e l r a first second v u w hit done
  · exact Or.inl hit

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyOnline
