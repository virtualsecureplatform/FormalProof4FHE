module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifBase
public import FormalProof4FHE.HasteBoots.HayateSwitchDifMatch
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifSerial

@[expose] public section
/-! One serial FFT iteration updates the current prefix. The two
half-buffers are disjoint. Transforming the difference completes the
odd half, while the sum becomes the next iteration's input. -/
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

namespace Serial

open NativeGoldSolinas (value add_value sub_value)
variable {u v z : Row} {w : F}

def plus (x y : F) := value (NativeGoldSolinas.add (reprWord x) (reprWord y))
def minus (x y : F) := value (NativeGoldSolinas.sub (reprWord x) (reprWord y))

theorem plus_eq (x y : F) : plus x y = x+y := by
  rw [plus,add_value,value_repr,value_repr]

theorem minus_eq (x y : F) : minus x y = x-y := by
  rw [minus,sub_value,value_repr,value_repr]

def butterfly (p q h : ℕ) (v : Row) :=
  writeAt (writeAt v p h (fun i => plus (v (p+i)) (v (q+i)))) q h
    (fun i => minus (v (p+i)) (v (q+i)))

def transform (d : ℕ) (w : F) (start size : ℕ) (v : Row) :=
  writeAt v start size (native d w (dropAt v start))

def executeTransform (d : ℕ) (tw : List NativeFieldRepresentation.GoldWord)
    (start size : ℕ) (v : Row) (wide : Bool := true) :=
  (Native.forward d tw (Native.represent (dropAt v start)) wide).map fun xs =>
    writeAt v start size (fun i => ((xs.map NativeFieldRepresentation.goldValue)[i]?).getD 0)

theorem executeTransform_eq (d : ℕ) (w : F) (start size : ℕ) (v : Row)
    (lo : 5 ≤ d) (hi : d ≤ 19) (wide : Bool := true) :
    executeTransform d (twiddles d w) start size v wide = some (transform d w start size v) := by
  rw [executeTransform,twiddles,Native.forward_eq _ _ _ lo hi wide]
  rfl

def sumDiff (d : ℕ) (v : Row) := butterfly 0 (2^d) (2^d) v
def updated (d : ℕ) (w : F) (v : Row) := transform d w (2^d) (2^d) (sumDiff d v)

theorem hit (u v : Row) (start : ℕ) {i : ℕ} (lt : i < n) :
    writeAt v start n u (start+i) = u i := by
  rw [writeAt,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem prior (u v : Row) (start n : ℕ) {i : ℕ} (lt : i < start) :
    writeAt v start n u i = v i := by
  rw [writeAt,ite_eq_right (by omega)]

theorem later (u v : Row) (start n : ℕ) {i : ℕ} (h : start+n ≤ i) :
    writeAt v start n u i = v i := by
  rw [writeAt,ite_eq_right (by omega)]

theorem sum (d : ℕ) (v : Row) :
    Same (2^d) (sumDiff d v) (HayateKeyTransform.low d v) := by
  intro i hi
  rw [sumDiff,butterfly,prior _ _ _ _ hi,Base.write_zero,patch,ite_eq_left hi,
    plus_eq,zero_add,HayateKeyTransform.low]

theorem sub (d : ℕ) (v : Row) :
    Same (2^d) (dropAt (sumDiff d v) (2^d)) (delta d v) := by
  intro i hi
  rw [dropAt,sumDiff,butterfly,hit _ _ _ hi,minus_eq,zero_add,delta]

theorem congr_native (same : Same (2^d) u v) : native d w u = native d w v := by
  have h : limbs d u = limbs d v := by
    unfold limbs
    congr 1
    funext i
    rw [same _ i.isLt]
  rw [native,native,h]

theorem prepare (d : ℕ) (w : F) (v : Row) :
    Same (2^d) (updated d w v) (HayateKeyTransform.low d v) := by
  intro i hi
  rw [updated,transform,prior _ _ _ _ hi]
  exact sum d v i hi

theorem odd (lo : 5 ≤ d) (hi : d ≤ 19) (v : Row) (i : ℕ) (h : i < 2^d) :
    updated d (generator (d+1)) v (2^d+i) =
      dif d (generator d) (highPart d (generator (d+1)) v) i := by
  rw [updated,transform,hit _ _ _ h,congr_native (sub d v),difference lo hi _ i h]

def Result (d : ℕ) (w : F) (v z : Row) :=
  Same (2^d) z (dif d w v) ∧ ∀ i, 2^d ≤ i → z i = v i

theorem extend (lo : 5 ≤ d) (hi : d ≤ 19)
    (next : Result d (generator d) (updated d (generator (d+1)) v) z) :
    Result (d+1) (generator (d+1)) v z := by
  constructor
  · intro i lt
    rw [dif,square lo hi]
    by_cases h : i < 2^d
    · rw [WhirBooleanRows.left h]
      exact (next.1.trans ((prepare d _ _).dif _)) i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_succ] at lt
    rw [WhirBooleanRows.right,next.2 _ (by omega),odd lo hi _ _ (by omega)]
  · intro i le
    rw [pow_succ] at le
    rw [next.2 _ (by omega),updated,transform,later _ _ _ _ (by omega),sumDiff,butterfly,
      later _ _ _ _ (by omega),later _ _ _ _ (by omega)]

end Serial

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
