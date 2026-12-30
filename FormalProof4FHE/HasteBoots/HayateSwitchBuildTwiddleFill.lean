module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddlePass

@[expose] public section
/-! Induct on the number of remaining entries. Each iteration
preserves the canonical running power, so the wrapping negation
agrees with subtraction in the stored inverse array. -/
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

namespace Twiddle
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTTwiddleIndices (forward inverse)
open ConcreteNTTTwiddleArray (inverseValue)
open ConcreteNTTDiv64Initialization (mulMod)

namespace Context
variable (c : Context) (i : ℕ) (wk : Limb)

theorem exit (v : V) (endAt : i = 2^c.d) :
    Path vm p (c.row i wk v 9) 1 (done v) := by
  have path := c.guard i wk v
  rw [ite_eq_right (by omega : ¬i < 2^c.d)] at path
  intro bank
  obtain ⟨b,eq⟩ := Entry.restart (path bank)
  rw [eq]
  exact ⟨rfl,rfl,rfl,trivial⟩

attribute [local irreducible] row done

theorem fill (k : ℕ) (a b : Array Limb) (out : Array Limb × Array Limb) (h : c.Valid)
    (endAt : i+k = 2^c.d) (hw : wk.val < goldilocksModulus)
    (built : ConcreteNTTTwiddleArray.fill gold c.w c.d k i wk a b = some out) :
    Path vm p (c.row i wk (both a b) 9) (fuel k i) (done (both out.1 out.2)) := by
  induction k generalizing i wk a b with
  | zero =>
    rw [ConcreteNTTTwiddleArray.fill] at built
    cases built
    exact c.exit i wk _ endAt
  | succ k ih =>
    rw [ConcreteNTTTwiddleArray.fill] at built
    split at built
    · rename_i ha
      split at built
      · rename_i hb
        have path := c.pass i wk a b h (by omega) hw ha hb
        have hw' : (mulMod gold wk c.w).val < goldilocksModulus := by
          rw [ConcreteNTTDiv64Initialization.mulMod_correct gold correct]
          exact Nat.mod_lt _ (by decide : 0 < gold.divisor.val)
        rw [fuel]
        exact path.trans (ih (i+1) _ _ _ (by omega) hw' built)
      contradiction
    contradiction

end Context

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
