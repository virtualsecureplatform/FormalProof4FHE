module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildPowerStep

@[expose] public section
/-! Binary exponentiation returns the initialized word formula
for all 64-bit inputs, including the separate exponent-zero path. -/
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

open ConcreteNTTDiv64Initialization (mulMod)
open ConcreteNTTInitializedPower (loop power)

namespace Power

theorem repeat_eq (s : State) (k : ℕ) (x y : Limb) :
    Returns vm p (row s k x y 3) (limb (loop s k x y)) := by
  induction k using Nat.strong_induction_on generalizing x y with
  | ind k ih =>
    rw [loop]
    have start := test s k x y
    split
    · rename_i le
      rw [ite_eq_right (not_lt.mpr le)] at start
      exact (finish s k x y).after start
    rename_i gt
    have h := Nat.lt_of_not_ge gt
    rw [ite_eq_left h] at start
    have near := start.trans (odd s k x y)
    have step := fun a => (ih (k/2) (Nat.div_lt_self (by omega) (by decide))
      (mulMod s x x) a).after (square s k x a)
    by_cases bit : k%2 = 1
    · rw [ite_eq_left bit] at near ⊢
      exact (step _).after (near.trans (accumulate s k x y))
    rw [ite_eq_right bit] at near ⊢
    exact (step _).after (near.trans (skip s k x y))

end Power

def exp (s x k : V) := run Power.vm Power.p [s,x,k]

theorem exp_eq (s : State) (x k : Limb) :
    exp (divisor s) (limb x) (limb k) = some (limb (power s x k)) := by
  obtain ⟨_ | k,h⟩ := k
  · apply run_eq
    exact ⟨2,rfl⟩
  apply (Power.repeat_eq s (k+1) x 1).start (n := 2)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

open ConcreteNTTInitializedSearch (word word_value)

theorem word_eq (x : ℕ) (hx : x < radix) : limb (word x) = .word x := by
  rw [limb,word_value _ hx]

theorem times_nat (s : State) {x y : ℕ} (hx : x < radix) (hy : y < radix) :
    times (divisor s) (.word x) (.word y) =
      some (.word (ConcreteNTTInitializedSearch.multiply s x y)) := by
  rw [← word_eq _ hx,← word_eq _ hy,times_eq]
  rfl

theorem exp_nat (s : State) {x y : ℕ} (hx : x < radix) (hy : y < radix) :
    exp (divisor s) (.word x) (.word y) =
      some (.word (ConcreteNTTInitializedSearch.power s x y)) := by
  rw [← word_eq _ hx,← word_eq _ hy,exp_eq]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
