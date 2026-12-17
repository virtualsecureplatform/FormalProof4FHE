module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskErase
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase

@[expose] public section
/-! Replay the auxiliary programs using the original sides for every selected branch. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskNeutral
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeMaskSelect (select selection)
open WhirHonestNativeMaskProducer (roots)
open WhirHonestCompleteCollect (chosen)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestDenominatorPair (Pair)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeMaskStage (Init)
open WhirTableInput (Side)
open WhirHonestNativeMaskRequest (configured)
open WhirHonestFourRoots (Roots)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (f g : Init) (left : Side 41) (right : Side 25)

local notation "V" => configured c d e l r a first second bs f g left right
local notation "U" => configured c d e l r a first second bs f g c.left c.right

local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y U
local notation "yes" => ready t x y U

open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeMaskReady (raw)
open WhirHonestNativeMaskErase (move same)
open WhirHonestNativeMaskTrace (actual)
open WhirHonestHeader (Header)
open WhirGoldFour (K)
local notation "B" => fixed (base Q yes)

set_option maxHeartbeats 850000 in
theorem built (rs : Roots) (o : Option (Pair (br b) (ks z) equations gates)) :
    select R ok rs o = move B (select Q yes rs o) left right := by
  cases o with
  | none => rfl
  | some out =>
    unfold select WhirHonestQuerySchedule.build
    dsimp only
    split
    · rename_i p
      split
      · rfl
      · rename_i h
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
    · rename_i h
      split
      · rename_i p
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
      · rfl

variable (w : World)
set_option maxHeartbeats 850000 in
theorem moved :
    chosen R ok w = move B (chosen Q yes w) left right := by
  rw [selection,selection,roots,roots,raw,raw]
  exact built t x y c d e l r a first second bs f g left right _ _

set_option maxHeartbeats 850000 in
theorem neutral (h : Header) (v : ℕ → K) :
    actual w h v t x y V = actual w h v t x y U := by
  unfold actual
  rw [moved]
  exact same h v B (chosen Q yes w) w left right
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskNeutral
