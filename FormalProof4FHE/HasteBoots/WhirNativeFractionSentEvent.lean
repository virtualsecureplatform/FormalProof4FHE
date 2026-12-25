module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedRun
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentLive
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentShape

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSentEvent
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

def ReadyAt (w : World) :=
  let cfg := withHeads c d e L H a first second (value S w)
  sampled (setup t x y cfg) (ready t x y cfg) w ∧ Good (if c.pow18 then 18 else 17) 267 w

/-- The same shared oracle supplies the two lookup samplers and
the four proof searches. Use the paired sampling budget only once. -/
theorem readyBound :
    law {w | ¬ ReadyAt t x y c d e l r a first second v u w} ≤ 1 / 2^128 := by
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
  by_cases h : Success t x y c d e L H a first second w
  · exact Or.inr (fun safe => bad ⟨h.sample,safe.2.2.2⟩)
  · exact Or.inl h

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSentEvent
