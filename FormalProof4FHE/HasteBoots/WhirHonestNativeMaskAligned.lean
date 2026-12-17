module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAtRoot
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse

@[expose] public section
/-! Align the decoder's arithmetic stage with the populated verifier at its honest parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAligned
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestCompleteCollect (sampled)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativeMaskRequest (configured send admitted)
open WhirHonestNativeHeaders (updated)
open WhirHonestNativeMaskAtRoot (source original current selected populated preserve)
open WhirHonestNativeMaskCase (anchor)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (f g : Init) (left : Side 41) (right : Side 25)

local notation "V" => configured c d e l r a first second bs f g left right
local notation "U" => withHeads c d e l r a first second bs
local notation "old" => updated d e l r first second bs
local notation "newPlan" => updated d e (put l f) (put r g) first second bs

local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y U
local notation "yes" => ready t x y U

variable (w : World) (h : Header) (body : Wire 11)
local notation "P" => send t x y c d e l r a first second bs f g left right h body
local notation "ad" => admitted t x y c d e l r a first second bs f g left right h body

local notation "D" => fill Q h body

set_option maxHeartbeats 900000 in
theorem aligned (hit : sampled Q yes w) :
    original w D yes (anchor w P ad) = current w P ad := by
  have firstV := (settings t x y V).first
  have firstU := (settings t x y U).first
  have eq := WhirHonestNativeMaskStages.rerun t x y c d e l r a first second bs f g left right w hit
  exact (source w D yes (anchor w P ad) (selected w P ad firstV)).trans
    ((preserve Q yes w h body firstU).trans
      (eq.symm.trans ((preserve R ok w h body firstV).symm.trans (populated w P ad firstV).symm)))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAligned
