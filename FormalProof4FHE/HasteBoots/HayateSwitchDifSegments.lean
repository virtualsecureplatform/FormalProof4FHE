module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPair

@[expose] public section
/-! Disjoint FFT chunks on a functional buffer. A pass over c
consecutive chunks replaces exactly the prefix of length c * len.
The next chunk still reads the original coefficients. -/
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


def dropAt (v : Row) (start : ℕ) : Row := fun i => v (start+i)

def writeAt (v : Row) (start size : ℕ) (a : Row) : Row := fun i =>
  if start ≤ i ∧ i < start + size then a (i-start) else v i

def writeBoth (v : Row) (start half : ℕ) (l r : Row) : Row :=
  writeAt (writeAt v start half l) (start+half) half r

def blocks (n : ℕ) (op : Row → Row) (v : Row) : Row :=
  fun i => op (dropAt v (i/n*n)) (i%n)

def done (n : ℕ) (op : Row → Row) (v : Row) (c : ℕ) :=
  patch (c*n) v (blocks n op v)

def Same (n : ℕ) (a b : Row) := ∀ i < n, a i = b i

theorem Same.trans {a b c : Row} (h : Same n a b) (k : Same n b c) :
    Same n a c := fun i hi => (h i hi).trans (k i hi)

theorem drop_drop (v : Row) (a b : ℕ) :
    dropAt (dropAt v a) b = dropAt v (a+b) := by
  funext i
  simp [dropAt,add_assoc]

theorem next_read (v u : Row) (start offset : ℕ) (h : start ≤ offset) :
    dropAt (patch start v u) offset = dropAt v offset := by
  funext i
  simp [dropAt,patch,show ¬offset+i < start by omega]

theorem write_step (v u l r : Row) (start h : ℕ)
    (left : ∀ i < h, l i = u (start+i))
    (right : ∀ i < h, r i = u (start+h+i)) :
    writeBoth (patch start v u) start h l r = patch (start+(h+h)) v u := by
  funext i
  unfold writeBoth writeAt patch
  by_cases pre : i < start
  · simp only [ite_eq_left pre,ite_eq_left (show i < start+(h+h) by omega),
      ite_eq_right (show ¬(start+h ≤ i ∧ i < start+h+h) by omega),
      ite_eq_right (show ¬(start ≤ i ∧ i < start+h) by omega)]
  by_cases low : i < start+h
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      left _ (by omega),Nat.add_sub_of_le (by omega)]
  by_cases high : i < start+(h+h)
  · rw [ite_eq_left (by omega),ite_eq_left high,right _ (by omega),Nat.add_sub_of_le (by omega)]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right pre,ite_eq_right high]

theorem block_at (op : Row → Row) (v : Row) (b i : ℕ) (h : i < n) :
    blocks n op v (b*n+i) = op (dropAt v (b*n)) i := by
  rw [blocks,Nat.mul_comm b n,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mul_comm]

theorem completed (op : Row → Row) (v : Row) {b c : ℕ} (hb : b < c) :
    Same n (dropAt (done n op v c) (b*n)) (op (dropAt v (b*n))) := by
  intro i hi
  have le : (b+1)*n ≤ c*n := Nat.mul_le_mul_right _ hb
  rw [Nat.succ_mul] at le
  rw [dropAt,done,patch,ite_eq_left (by omega),block_at _ _ _ _ hi]

def layer (h : ℕ) (w : F) (v : Row) : Row := fun i =>
  if i < h then v i + v (h+i) else (v (i-h) - v i) * w^(i-h)

theorem layer_l (w : F) (v : Row) {h i : ℕ} (hi : i < h) :
    layer h w v i = v i + v (h+i) := ite_eq_left hi

theorem layer_r (w : F) (v : Row) (h i : ℕ) :
    layer h w v (h+i) = (v i - v (h+i)) * w^i := by
  rw [layer,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem step_layer (w : F) (v l r : Row) (b h : ℕ)
    (left : ∀ i < h, l i = v (b*(h+h)+i) + v (b*(h+h)+h+i))
    (right : ∀ i < h, r i = (v (b*(h+h)+i) - v (b*(h+h)+h+i)) * w^i) :
    writeBoth (done (h+h) (layer h w) v b) (b*(h+h)) h l r =
      done (h+h) (layer h w) v (b+1) := by
  unfold done
  rw [Nat.succ_mul]
  apply write_step
  · intro i hi
    rw [left i hi,block_at _ _ _ _ (by omega),layer_l _ _ hi,dropAt,dropAt,add_assoc]
  · intro i hi
    rw [right i hi,add_assoc (b*(h+h)) h i,block_at _ _ _ _ (by omega),
      layer_r,dropAt,dropAt]

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
