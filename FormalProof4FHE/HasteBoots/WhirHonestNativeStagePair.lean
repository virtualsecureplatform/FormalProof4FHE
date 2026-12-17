module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeKeys

@[expose] public section
/-! Instantiate both comparison stages, using the same 25 padded coefficient
and borrow rows for the key-switch lookup and the lifted opening. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeStagePair
open NativeRootMessage (Digest)
open WhirHonestNativeStage (Stage)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound job brWords ksWords)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeSchema (blind switchBank blind_member switch_member)
open WhirHonestNativePhysical (rows storage)
open WhirHonestNativeRegistry (smallRows)
open WhirHonestNativePacked (Storage stageFrom)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)

def keyStorage : Storage (right ks b) (job a b).right (ksWords t x y a b) :=
  ⟨smallRows t x y,fun i _ => some i,fun _ _ _ => rfl⟩

variable (h : Bound t x y a b)

def rotation (ok : Bound t x y a b) : Stage (job a b).left (blind a) 186 :=
  stageFrom (left br a) (job a b).left (blind a).columns
    (brWords t x y a b) (storage t x y a b) ok.rotation (fun _ _ => blind_member a _)

def switching (ok : Bound t x y a b) : Stage (job a b).right (switchBank b) 25 :=
  stageFrom (right ks b) (job a b).right (switchBank b).columns
    (ksWords t x y a b) (keyStorage t x y a b) ok.switching (fun _ _ => switch_member b _)

theorem sources :
    (rotation t x y a b h).source.src.v = rows t x y ∧
    (switching t x y a b h).source.src.v = smallRows t x y := ⟨rfl,rfl⟩

theorem native (i : Fin 25) (k : ℕ) :
    (if hi : i.val < 13 then WhirHonestNativeKeys.coefficients t x y ⟨i.val,by omega⟩ k
      else WhirHonestNativeKeys.borrows t x y ⟨i.val-13,by omega⟩ k) =
      (switching t x y a b h).source.src.v i k :=
  WhirHonestNativeKeys.source t x y i k
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeStagePair
