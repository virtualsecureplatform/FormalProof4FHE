module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewConstants

@[expose] public section
/-! Verify the final map, collect and record aggregate. The
Shoup arrays occupy slots 2, 4 and 6. Slot 5 is the full inverse table. -/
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

def reverseWords := indices ((List.range (2^a.d)).map (ConcreteNTTBitReverse.word a.d)).toArray
def complete := a.row 116 ((234,a.reverseWords)::a.scalars)
def packed := Cell.present (plan (assemble a.d a.stage))

attribute [local irreducible] collect

theorem reverse (lo : 0 < a.d) (hi : a.d < 64) :
    Path vm p a.counted 2 a.complete := by
  intro b
  let m := a.counted.before vm p b 1
  change Entry.has _ (Code.resume 234 116
    ((collect (.pair (.word (2^a.d)) (fields [.word a.d]))).map (·,m)))
  rw [collect_eq _ _ lo hi.le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem empty : array #[] = zeroes 0 := array_zero 0

theorem finish : Output vm p a.complete observed (some a.packed) := by
  intro b
  refine ⟨1,?_⟩
  let inv := ConcreteNTTPlanConstants.inverse gold (2^a.d)
  change _ = some (some (Cell.present (fields
    [limb a.w,array a.powers,array #[],array a.tw.1,array #[],array a.tw.2,array #[],
      modulus,divisor gold,limb (ConcreteNTTPlanConstants.barrett gold 64),
      limb (ConcreteNTTPlanConstants.bitLength gold),limb inv,
      limb (ConcreteNTTPlanConstants.shoup gold inv 64),a.reverseWords])))
  rw [empty]
  rfl

attribute [local irreducible] row counted complete powered

theorem result (lo : 0 < a.d) (hi : a.d < 64) :
    Output vm p (a.row 100) observed (some a.packed) :=
  a.finish.after (((a.invert hi).trans (a.constants hi)).trans (a.reverse lo hi))

end Arrays

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
