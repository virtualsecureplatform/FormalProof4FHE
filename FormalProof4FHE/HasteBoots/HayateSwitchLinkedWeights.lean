module
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedClaims
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameOffer

@[expose] public section
/-! The batch call draws one flat vector. Check the wrapped machine
word in the request and the two slices consumed by the arithmetic.
The order of the last slice is the sorted order of distinct columns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


open TranscriptFrame (littleEndian)

theorem le_mod (width z : ℕ) :
    littleEndian width (z % 256^width) = littleEndian width z := by
  induction width generalizing z with
  | zero => rfl
  | succ width ih =>
    rw [littleEndian,littleEndian,pow_succ,Nat.mod_mul_left_div_self,ih]
    congr 1
    apply Fin.ext
    exact Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)

theorem request_mod (label : InputIndexedOracle.Byte) (z : ℕ) :
    Wire.request label (z % 2^64) = Wire.request label z := by
  unfold Wire.request
  rw [show 2^64 = (256:ℕ)^8 by decide,le_mod]

variable {p : Plan K}

def coeffArray (ids : p.Draws) (β : p.Coeff ids) := (coeffLayout p.t (picks ids)).symm β

def coeffTail (ids : p.Draws) (β : p.Coeff ids) (l : Fin (p.t + (picks ids).card)) :=
  coeffArray (p := p) ids β l.succ

theorem flatWeighted (ids : p.Draws) (β : p.Coeff ids) (v : K) (xs : List K) :
    coeffArray (p := p) ids β 0 * v +
      dot (coeffTail (p := p) ids β) (Rust.takeN (p.t + (picks ids).card) 0 xs) =
      Model.weighted (p := p) ids β v xs := by
  obtain ⟨bs,rfl⟩ := (coeffLayout p.t (picks ids)).surjective β
  unfold coeffTail coeffArray Model.weighted dot
  rw [Fin.sum_univ_add]
  simp only [target_first,sample_offset,queried_offset,Equiv.symm_apply_apply,Rust.takeN,
    Fin.val_natAdd,List.getElem?_drop,Fin.val_castAdd]
end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
