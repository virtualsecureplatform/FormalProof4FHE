module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAvailable
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskOnline

@[expose] public section
/-! Generate and submit the wire for the two populated lookup sides under the fixed decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProver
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
noncomputable section

open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeResult (Roots)
open WhirHonestNativeMaskAvailable (Checked checked)
open WhirHonestNativeMaskBound (Connected)
open WhirHonestNativeMaskRequest (configured)

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))

local notation "F" => input v a c.profile (WhirHonestNativeMinePlan.Packet.cfg (left p a))
local notation "G" => input u a c.profile (WhirHonestNativeSwitchPacket.Packet.cfg (right p a))
local notation "B" => WhirHonestNativePairedCheck.first t x y c w p a v valid
local notation "K" => WhirHonestNativePairedCheck.second t x y c w p a u
local notation "L" => install v l
local notation "R" => install u r

local notation "U" => withHeads c d e L R a first second bs

local notation "D" => publicDecoder t x y c d e L R a first second
def populated := configured c d e L R a first second bs F G B K

def Conditional := ∃ slot : WhirTableSlots.Valid (main t x y w c.lc) (2^39),
  ∀ (rs : Roots) (i : Fin 32265),
    Checked w (recordHeader t x y U rs i w) t x y
      (populated t x y c d e l r a first second bs v u w p slot) D

theorem verified (given : Connected t x y c d e l r a first second bs v u w p) :
    Conditional t x y c d e l r a first second bs v u w p := by
  obtain ⟨slot,links⟩ := given
  exact ⟨slot,fun rs i => checked w (recordHeader t x y U rs i w) t x y
    (populated t x y c d e l r a first second bs v u w p slot) D (links rs i)⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskProver
