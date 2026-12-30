module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifOrder
public import FormalProof4FHE.HasteBoots.HayateSwitchDifDenseLoop
public import FormalProof4FHE.HasteBoots.HayateSwitchDifSerial

@[expose] public section
/-! Run whole chunks through the three WHIR callbacks. Each
output chunk either contains a single butterfly stage or the full
serial transform. The sparse shortcut requires zero padding. -/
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

def Padded (active n : ℕ) (v : Row) := ∀ i, active ≤ i → i < n → v i = 0

def Zeros (active n count : ℕ) (v : Row) :=
  ∀ b < count, Padded active n (dropAt v (b*n))


def combine (h : ℕ) (x : Row × Row) : Row :=
  fun i => if i < h then x.1 i else x.2 (i-h)

def dense (h : ℕ) (w : F) (v : Row) : Option Row :=
  (Dense.run ⟨h,w,v,dropAt v h⟩).map (combine h)

def sparse (h a : ℕ) (w : F) (v : Row) : Option Row :=
  (Sparse.run .whole ⟨h,a,w,v,dropAt v h⟩).map (combine h)

def serial (n : ℕ) (w : F) (v : Row) : Option Row :=
  (Serial.chunk Serial.run n w v).map Prod.snd

theorem combine_eq (h : ℕ) (w : F) (v l r : Row)
    (lo : ∀ i < h, l i = v i + v (h+i))
    (hi : ∀ i < h, r i = (v i - v (h+i)) * w^i) :
    Same (h+h) (combine h (l,r)) (layer h w v) := by
  intro i lt
  by_cases e : i < h
  · rw [combine,ite_eq_left e,layer_l _ _ e]
    exact lo _ e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [combine,ite_eq_right (by omega),Nat.add_sub_cancel_left,layer_r]
  exact hi j (by omega)

theorem dense_eq (h : ℕ) (w : F) (v : Row) :
    ∃ u, dense h w v = some u ∧ Same (h+h) u (layer h w v) := by
  rw [dense,Dense.run_eq,Option.map_some]
  refine ⟨_,rfl,combine_eq _ _ _ _ _ ?_ ?_⟩
  · intro i lt
    rw [Dense.finalL,patch,ite_eq_left lt]
    rfl
  · intro i lt
    rw [Dense.finalR,patch,ite_eq_left lt]
    rfl

theorem sparse_eq {h a : ℕ} (w : F) (v : Row) (le : a ≤ h) (pad : Padded a (h+h) v) :
    ∃ u, sparse h a w v = some u ∧ Same (h+h) u (layer h w v) := by
  let q : Sparse.Job := ⟨h,a,w,v,dropAt v h⟩
  have fit : Sparse.Fits .whole q := ⟨le,by decide⟩
  rw [sparse,Sparse.run_eq .whole q fit,Option.map_some]
  refine ⟨_,rfl,combine_eq _ _ _ _ _ ?_ ?_⟩
  · intro i lt
    rw [pad (h+i) (by omega) (by omega),add_zero]
  · intro i lt
    change patch a (dropAt v h) (Sparse.output .whole q) i = _
    rw [pad (h+i) (by omega) (by omega),sub_zero,patch]
    by_cases hi : i < a
    · rw [ite_eq_left hi]
      change v i * w^(0+i) = _
      rw [zero_add]
    rw [ite_eq_right hi,dropAt,pad (h+i) (by omega) (by omega),
      pad i (by omega) (by omega),zero_mul]

def bulk (n c : ℕ) (task : Row → Option Row) (v : Row) : Option Row :=
  scatter v 0 (c*n) n (fun b => task (dropAt v (b*n)))

theorem bulk_dense (h c : ℕ) (pos : 0 < h) (w : F) (v : Row) :
    bulk (h+h) c (dense h w) v = some (done (h+h) (layer h w) v c) :=
  scatter_chunks _ _ _ _ _ (by omega) (fun _ _ => dense_eq _ _ _)

theorem bulk_sparse {h a c : ℕ} (pos : 0 < h) (le : a ≤ h) (w : F) (v : Row)
    (pad : Zeros a (h+h) c v) :
    bulk (h+h) c (sparse h a w) v = some (done (h+h) (layer h w) v c) :=
  scatter_chunks _ _ _ _ _ (by omega) (fun i hi => sparse_eq _ _ le (pad i hi))

theorem bulk_serial (c : ℕ) (lo : 5 ≤ d) (hi : d ≤ 20) (v : Row) :
    ∃ z, bulk (2^d) c (serial (2^d) (generator d)) v = some z ∧
      Complete d c (generator d) v z := by
  refine ⟨done (2^d) (dif d (generator d)) v c,?_,fun _ hb => completed _ _ hb⟩
  apply scatter_chunks _ _ _ _ _ (by positivity)
  intro b _
  obtain ⟨z,hz,t⟩ := Serial.chunk_eq lo hi (dropAt v (b*2^d))
  exact ⟨z,by rw [serial,hz]; rfl,t⟩

end Parallel

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
