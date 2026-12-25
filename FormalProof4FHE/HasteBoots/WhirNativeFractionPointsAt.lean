module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPoint
public import FormalProof4FHE.HasteBoots.WhirHonestNativeStagePair

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPointsAt

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound job brWords ksWords)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeSchema (blind switchBank blind_member switch_member)
open WhirHonestNativePhysical (rows storage)
open WhirHonestNativeRegistry (smallRows)
open WhirHonestNativeStagePair (keyStorage rotation switching)
open WhirHonestNativeBlinding (install Blinding)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeStage (input branch)
open WhirHonestNativeProjection (query)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestRequery (stage)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirNativeFractionPoint (retarget)
open WhirNativeFractionParameter (fixed)
open WhirNativeFractionStageView (program props)
open WhirNativeFractionStageViewPair (sample viewed)
open WhirHonestNativeBook renaming left → leftBook, right → rightBook
noncomputable section
variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (h : Bound t x y a b) (pr : Digest) (mem : Memory)
    (l : Blinding 186) (r : Blinding 25) (bs : Input × Input)
    (u : Chain (WhirHonestNativeLookup.br br) equations gates)
    (v : Chain (WhirHonestNativeLookup.ks ks) equations gates)
local notation "L" => install l (rotation t x y a b h)
local notation "R" => install r (switching t x y a b h)
local notation "H" => attach L (Prod.fst bs)
local notation "J" => attach R (Prod.snd bs)
local notation "L0" => stage (branch H) u (input H)
local notation "R0" => stage (branch J) v (input J)
local notation "L1" => fixed leftBook (query (left br a) u) (rows t x y) l (Prod.fst bs)
local notation "R1" => fixed rightBook (query (right ks b) v) (smallRows t x y) r (Prod.snd bs)

theorem rotationAt : program pr mem L0 = program pr mem L1 :=
  retarget pr mem (left br a) (job a b).left (blind a).columns
    (brWords t x y a b) (storage t x y a b) h.rotation
    (fun _ _ => blind_member a _) l bs.1 u

theorem switchingAt : program pr mem R0 = program pr mem R1 :=
  retarget pr mem (right ks b) (job a b).right (switchBank b).columns
    (ksWords t x y a b) (keyStorage t x y a b) h.switching
    (fun _ _ => switch_member b _) r bs.2 v

theorem programs : sample pr mem L0 R0 = sample pr mem L1 R1 := by
  unfold sample
  rw [rotationAt,switchingAt]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPointsAt
