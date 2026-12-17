module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSample
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskNeutral

@[expose] public section
/-! Select the actual sender programs for the package from the recorded prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPick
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
open WhirHonestNativeResult (Roots)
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

local notation "L" => install v l
local notation "R" => install u r
local notation "U" => withHeads c d e L R a first second bs
local notation "N" => configured c d e L R a first second bs F G c.left c.right
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativeMaskSample (sample readHeader)
open WhirHonestNativeMaskTarget (Matches)
open WhirHonestAdaptivePlan (cost value charge result)
open WhirGoldFour (K)
open WhirHonestCompleteCollect (sampled)
variable (rs : Roots) (i : Fin 32265) (mask : ℕ → K)

def pick :=
  OracleProgram.bind (readHeader t x y U rs i) fun h => sample t x y N h mask

local notation "P" => pick t x y c d e l r a first second bs v u p rs i mask

theorem price : cost P w ≤ 2^46 := by
  rw [pick,charge]
  exact (Nat.add_le_add (WhirHonestNativeMaskSample.read t x y U rs i w).1
    (WhirHonestNativeMaskSample.price t x y N _ mask w)).trans (by decide)

theorem selected (hit : sampled (setup t x y U) (ready t x y U) w) :
    Matches t x y c d e l r a first second bs v u w p rs i mask (value P w) := by
  have ok := WhirHonestNativeMaskReuse.populated t x y c d e L R a first second bs F G
    c.left c.right w hit
  have eq : value P w = WhirHonestNativeMaskTrace.actual w (recordHeader t x y U rs i w)
      mask t x y N := by
    rw [pick,result,(WhirHonestNativeMaskSample.read t x y U rs i w).2]
    exact WhirHonestNativeMaskSample.recover t x y N _ mask w ok
  intro slot
  refine Eq.trans ?_ eq.symm
  exact WhirHonestNativeMaskNeutral.neutral t x y c d e L R a first second bs F G
    (WhirHonestNativePairedCheck.first t x y c w p a v slot)
    (WhirHonestNativePairedCheck.second t x y c w p a u) w (recordHeader t x y U rs i w) mask
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPick
