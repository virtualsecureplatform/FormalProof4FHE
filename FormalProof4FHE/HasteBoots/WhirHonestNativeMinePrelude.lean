module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMineSelect

@[expose] public section
/-! Joint prelude and compact BR check on the same random oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrelude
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
open WhirHonestNativeMineSelect (pick small selected)
open WhirHonestNativeShared (Success)
open WhirHonestNativeMineBound (Pass)
open WhirMainStages (bits)
open MeasureTheory

local notation "P" => pick t x y c d e l r a first second v u

theorem price (w : World) : cost P w ≤ 2^46 := by
  rw [pick,WhirHonestAdaptivePlan.charge]
  exact (Nat.add_le_add (WhirHonestNativeSelectCost.total t x y c d e L H a first second w)
    (small t x y c d e l r a first second v u _ w)).trans (by decide)

theorem assigned (data : l.source.src.v = rows t x y) (w : World)
    (h : Success t x y c d e L H a first second w) :
    Ready t x y c.profile v (value P w) := by
  rw [pick,WhirHonestAdaptivePlan.result]
  exact selected t x y c d e l r a first second v u (value S w) w data h.sample

def Completed (w : World) :=
  Success t x y c d e L H a first second w ∧
  Pass t x y c.lc c.profile (bits c.pow18) c.first v w (value P w)

theorem bound (data : l.source.src.v = rows t x y) (plain : v.rows = 0) :
    law {w | ¬ Completed t x y c d e l r a first second v u w} ≤
      1 / 2^128 + 1 / 2^129 := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (WhirHonestNativeShared.bound t x y c d e L H a first second)
    (WhirHonestNativeMineBound.bound t x y c.lc c.profile (bits c.pow18) c.first v P plain)))
  intro w bad
  by_cases h : Success t x y c d e L H a first second w
  · exact Or.inr ⟨price t x y c d e l r a first second v u w,
      assigned t x y c d e l r a first second v u data w h,fun pass => bad ⟨h,pass⟩⟩
  · exact Or.inl h
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrelude
