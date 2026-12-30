module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRoot

@[expose] public section
/-! The vector cell contains the exact limb at every in-bounds
index. A mutable projection into one of a pair of arrays leaves the
other array intact. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

def array (xs : Array Limb) : V :=
  .vector xs.size (fun i => limb (xs[i]?.getD 0))

def zeroes (n : ℕ) : V := .vector n (fun _ => .word 0)

theorem array_zero (n : ℕ) : array (Array.replicate n 0) = zeroes n := by
  rw [array,Array.size_replicate,zeroes]
  congr 1
  funext i
  rw [Array.getElem?_replicate]
  split <;> rfl

theorem set_eq (xs : Array Limb) (i : ℕ) (w : Limb) (hi : i < xs.size) :
    (array xs).replace [i] (limb w) = array (xs.set i w hi) := by
  simp only [array,Cell.replace,hi,ite_true,Array.size_set]
  congr 1
  funext j
  rw [Array.getElem?_set hi]
  by_cases h : j = i
  · subst j
    simp only [ite_true,Option.getD_some]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem left_set (xs : Array Limb) (v : V) (i : ℕ) (w : Limb) (hi : i < xs.size) :
    (Cell.pair (array xs) v).replace [0,i] (limb w) = .pair (array (xs.set i w hi)) v := by
  rw [← set_eq]
  simp only [Cell.pair,Cell.replace]
  congr 1
  funext j
  split <;> simp_all only [ite_true]

theorem right_set (v : V) (xs : Array Limb) (i : ℕ) (w : Limb) (hi : i < xs.size) :
    (Cell.pair v (array xs)).replace [1,i] (limb w) = .pair v (array (xs.set i w hi)) := by
  rw [← set_eq]
  simp only [Cell.pair,Cell.replace]
  congr 1
  funext j
  by_cases h : j = 1
  · subst j
    rfl
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
