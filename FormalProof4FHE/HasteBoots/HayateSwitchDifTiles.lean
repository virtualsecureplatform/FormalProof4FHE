module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifBulk

@[expose] public section
/-! A zip of equal-length slices is enumerated in 2048-element
tiles. The last tile uses its actual length. On a padded chunk, only
writing this prefix of the right slice realizes the entire DIF step. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers

namespace Parallel


def tiles (p q a : ℕ) (w : F) (v : Row) : Option Row :=
  scatter v q a 2048 fun b =>
    let n := width a 2048 b
    (Sparse.run (.tile b)
      ⟨n,n,w,dropAt v (p+b*2048),dropAt v (q+b*2048)⟩).map Prod.snd

theorem tiles_eq (p q a : ℕ) (w : F) (v : Row) (fit : a < 2^64) :
    tiles p q a w v = some (writeAt v q a (fun j => v (p+j)*w^j)) := by
  apply scatter_eq _ _ _ _ _ _ (by decide)
  intro b hb
  let n := width a 2048 b
  let t : Sparse.Job := ⟨n,n,w,dropAt v (p+b*2048),dropAt v (q+b*2048)⟩
  obtain ⟨r,e,h⟩ := Sparse.tile t b (hb.trans fit)
  refine ⟨r,congrArg (Option.map Prod.snd) e,?_⟩
  intro i hi
  rw [h _ hi]
  simp only [t,dropAt,add_assoc]

theorem write_same (v : Row) (p h : ℕ) :
    writeAt v p h (dropAt v p) = v := by
  funext i
  rw [writeAt]
  split
  · rw [dropAt,Nat.add_sub_of_le (by omega)]
  rfl

theorem shorten (v z : Row) (p h a : ℕ) (le : a ≤ h) :
    writeAt v p h (patch a (dropAt v p) z) = writeAt v p a z := by
  funext i
  unfold writeAt patch dropAt
  split_ifs <;> first | rfl | omega | rw [Nat.add_sub_of_le (by omega)]

theorem tiled_layer {a h : ℕ} (le : a ≤ h) (small : a < 2^64)
    (w : F) (v : Row) (b : ℕ)
    (pad : Padded a (h+h) (dropAt v (b*(h+h)))) :
    let p := b*(h+h)
    tiles p (p+h) a w (done (h+h) (layer h w) v b) =
      some (done (h+h) (layer h w) v (b+1)) := by
  intro p
  let u := done (h+h) (layer h w) v b
  let z : Row := fun j => u (p+j)*w^j
  have zero : ∀ j < h, v (p+h+j) = 0 := by
    intro j lt
    rw [add_assoc]
    exact pad (h+j) (by omega) (by omega)
  have nextL : ∀ j, u (p+j) = v (p+j) := by
    intro j
    exact congrFun (next_read v (blocks (h+h) (layer h w) v) p p le_rfl) j
  have nextR : dropAt u (p+h) = dropAt v (p+h) := next_read _ _ _ _ (by omega)
  rw [tiles_eq _ _ _ _ _ small]
  apply congrArg some
  have write : writeBoth u p h (dropAt u p) (patch a (dropAt u (p+h)) z) =
      writeAt u (p+h) a z := by
    rw [writeBoth,write_same,shorten _ _ _ _ _ le]
  refine write.symm.trans (step_layer w v _ _ b h ?_ ?_)
  · intro i hi
    rw [dropAt,nextL,zero _ hi,add_zero]
  · intro i hi
    rw [zero _ hi,sub_zero,patch,nextR]
    by_cases lt : i < a
    · rw [ite_eq_left lt]
      change u (p+i)*w^i = _
      rw [nextL]
    have e : v (p+i) = 0 := pad i (by omega) (by omega)
    rw [ite_eq_right lt,dropAt,zero _ hi,e,zero_mul]

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
