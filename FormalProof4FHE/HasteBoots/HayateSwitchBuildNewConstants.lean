module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewArrays

@[expose] public section
/-! Both u128 divisions are guarded. Relate the power, Shoup
quotient, bit length and Barrett constant to the stored word formulas. -/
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

namespace NewPlan
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTDiv64Initialization (mulMod)
open ConcreteNTTGoldPlan (Plan assemble)

namespace Arrays
variable (a : Arrays)

open ConcreteNTTPlanConstants (inverse shoup bitLength barrett)

def powered := a.row 102 [(201,limb (inverse gold (2^a.d)))]

def scalars : Live Unit :=
  [(201,limb (inverse gold (2^a.d))),(207,limb (shoup gold (inverse gold (2^a.d)) 64)),
    (216,limb (bitLength gold)),(225,limb (barrett gold 64))]

def counted := a.row 110 ((232,.word a.d)::a.scalars)

attribute [local irreducible] exp

theorem exp_inv (n : ℕ) (fit : n < radix) :
    exp (divisor gold) (.word n) (.word ((goldilocksModulus+2^64-2)%2^64)) =
      some (limb (inverse gold n)) := by
  rw [exp_nat gold fit (by decide)]
  rfl

theorem invert (hi : a.d < 64) : Path vm p (a.row 100) 1 a.powered := by
  intro b
  let m := (a.row 100).before vm p b 0
  change Entry.has _ (Code.resume 201 102
    ((exp (divisor gold) (.word (2^a.d)) (.word ((goldilocksModulus+2^64-2)%2^64))).map (·,m)))
  rw [exp_inv _ (Nat.pow_lt_pow_right (by decide) hi)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem shoup_eq (x : Limb) :
    (((x.val <<< 64)%2^128)/goldilocksModulus)%2^64 = (shoup gold x 64).val := by
  rw [Nat.shiftLeft_eq]
  rfl

theorem constants (hi : a.d < 64) :
    Path vm p a.powered 4 a.counted := by
  intro b
  let m := a.powered.before vm p b 3
  change Entry.has _ (Progress.atBlock 110 (m.write 232 (.word (count (2^a.d)))))
  rw [count_pow _ hi]
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact congrArg Cell.word (shoup_eq (inverse gold (2^a.d)))

end Arrays

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
