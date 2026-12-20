module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHeader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObservePopulated
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativePairedWire (left right)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)

open WhirMainStages (bits)
open WhirHonestNativeMaskProver (populated)
open WhirNativeFractionObserveOpen (blind switch)

local notation "L" => left p a
local notation "R" => right p a
local notation "g" => bits c.pow18

set_option maxRecDepth 4096 in
theorem filled (w : World) (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39)) :
    ∀ᶠ o in 𝓝 w, ∀ h : WhirTableSlots.Valid (main t x y o c.lc) (2^39),
      populated t x y c d e l r a first second bs v u o p h =
        populated t x y c d e l r a first second bs v u w p valid := by
  have hl := blind t x y c.lc c.profile g c.first 9 (L).cfg (L).msg v a w valid
  have hr := switch t x y c.rc c.profile g c.second 9 u R w
  filter_upwards [hl,hr] with q eq res
  intro h
  simp only [populated,WhirHonestNativePairedCheck.first,WhirHonestNativePairedCheck.second,eq h,res]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObservePopulated
