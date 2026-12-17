module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSender
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTarget

@[expose] public section
/-! Relate coverage at the replayed job to success of the honest sender. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCover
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
local notation "U" => withHeads c d e L H a first second (value S w)
local notation "F" => fixed (base (setup t x y U) (ready t x y U))
local notation "J" => value (replay (setup t x y U) (ready t x y U)) w

variable (rs : Roots) (i : Fin 32265) (mask : ℕ → K)
open WhirHonestNativeMaskTarget (Plan)
open WhirHonestNativeMaskTrace (Small Safe)
open WhirHonestMining (Good)
open WhirHonestNativeMaskSender (send fromJob)

def matchesAt (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World) (out : Plan) :=
  WhirHonestNativeMaskTarget.Matches t x y c d e l r a first second bs v u w
    (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) rs i mask out

def matchesPlan := matchesAt t x y c d e l r a first second v u w rs i mask (value S w) J

theorem atJob (bs : Input × Input)
    (j : Job (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) × World)
    (ok : WhirHonestNativeMaskResult.Output t x y c d e l r a first second v u w bs j)
    (out : Plan) (eq : matchesAt t x y c d e l r a first second v u w rs i mask bs j out)
    (nonce : Good (if c.pow18 then 18 else 17) 267 w) :
    Small w out ∧ (Safe c.profile 9 w out →
      fromJob t x y c d e l r a first second v u w rs i mask bs j ≠ none) :=
  WhirHonestNativeMaskTarget.sufficient t x y c d e l r a first second bs v u w
    (package (fixed (base (setup t x y (withHeads c d e L H a first second bs))
      (ready t x y (withHeads c d e L H a first second bs)))) j.1 j.2) rs i mask out eq ok nonce

theorem correct (ok : WhirHonestNativeMaskResult.Conditional t x y c d e l r a first second v u w)
    (out : Plan) (eq : matchesPlan t x y c d e l r a first second v u w rs i mask out)
    (nonce : Good (if c.pow18 then 18 else 17) 267 w) :
    Small w out ∧ (Safe c.profile 9 w out →
      send t x y c d e l r a first second v u w rs i mask ≠ none) :=
  atJob t x y c d e l r a first second v u w rs i mask (value S w) J ok out eq nonce
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCover
