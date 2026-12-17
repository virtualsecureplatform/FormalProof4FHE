module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPick

@[expose] public section
/-! The complete bounded selector for both adaptive histories of the sender. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelector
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

variable (rs : Roots) (i : Fin 32265) (mask : ℕ → K)
open WhirHonestNativeMaskTarget (Plan)

open WhirHonestAdaptivePlan (charge result cost)
open WhirHonestNativeMaskCover (matchesPlan matchesAt)
open WhirHonestNativeSeed (shape)
open WhirHonestNativeShared (Success)
open OracleProgram (Program)

section
variable (bs : Input × Input)
local notation "Q" => withHeads c d e L H a first second bs
local notation "T" => setup t x y Q
local notation "ok" => ready t x y Q
local notation "B" => fixed (base T ok)

def continuation (j : Job B × World) : Program Plan :=
  WhirHonestNativeMaskPick.pick t x y c d e l r a first second bs v u
    (package B j.1 j.2) rs i mask

theorem item (j : Job B × World) (hit : WhirHonestCompleteCollect.sampled T ok w) :
    cost (continuation t x y c d e l r a first second v u rs i mask bs j) w ≤ 2^46 ∧
    matchesAt t x y c d e l r a first second v u w rs i mask bs j
      (value (continuation t x y c d e l r a first second v u rs i mask bs j) w) := by
  unfold matchesAt continuation
  exact ⟨WhirHonestNativeMaskPick.price t x y c d e l r a first second bs v u w
      (package B j.1 j.2) rs i mask,
    WhirHonestNativeMaskPick.selected t x y c d e l r a first second bs v u w
      (package B j.1 j.2) rs i mask hit⟩

def stage : Program Plan :=
  OracleProgram.bind (replay T ok)
    (continuation t x y c d e l r a first second v u rs i mask bs)

local notation "C" => stage t x y c d e l r a first second v u rs i mask bs

theorem paired (hit : WhirHonestCompleteCollect.sampled T ok w) :
    cost C w ≤ 2^45 + 2^46 ∧
    matchesAt t x y c d e l r a first second v u w rs i mask bs
      (value (replay T ok) w) (value C w) := by
  rw [stage,charge,result]
  obtain ⟨a1,a2⟩ := item t x y c d e l r a first second v u w rs i mask bs
    (value (replay T ok) w) hit
  exact ⟨Nat.add_le_add (WhirHonestNativeExposure.charge T ok (shape t x y Q) w) a1,a2⟩
end

def selector : Program Plan :=
  OracleProgram.bind S (stage t x y c d e l r a first second v u rs i mask)

local notation "P" => selector t x y c d e l r a first second v u rs i mask

theorem selects (hit : Success t x y c d e L H a first second w) :
    cost P w ≤ 2^47 ∧
    matchesPlan t x y c d e l r a first second v u w rs i mask (value P w) := by
  rw [selector,charge,result]
  have pair := paired t x y c d e l r a first second v u w rs i mask (value S w) hit.sample
  exact ⟨(Nat.add_le_add (WhirHonestNativeSelectCost.total t x y c d e L H a first second w)
    pair.1).trans (by decide),pair.2⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelector
