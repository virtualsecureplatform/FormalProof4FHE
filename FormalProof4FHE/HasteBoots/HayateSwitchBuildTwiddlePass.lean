module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddleInverse

@[expose] public section
/-! One full twiddle iteration, with the exact two return lengths
and no assumption that the original arrays have the intended entries. -/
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

attribute [local irreducible] rem

theorem next (v : V) (fit : i+1 < radix) :
    Path vm p (c.row i wk v 26) 2 (c.row (i+1) (mulMod gold wk c.w) v 9) := by
  rw [← Nat.mod_eq_of_lt fit]
  intro bank
  let e := c.row i wk v 26
  let m := e.before vm p bank 0
  have h : vm.run p (e.start bank) 1 =
      Code.resume 51 30 ((rem (.wide (wk.val*c.w.val%2^128)) (divisor gold)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,h,rem_product]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def cost (j : ℕ) := if j = 0 then 10 else 11

attribute [local irreducible] row inv fw opposite

theorem pass (a b : Array Limb) (h : c.Valid)
    (hi : i < 2^c.d) (hw : wk.val < goldilocksModulus)
    (ha : forward c.d i < a.size) (hb : inverse c.d i < b.size) :
    Path vm p (c.row i wk (both a b) 9) (cost i)
      (c.row (i+1) (mulMod gold wk c.w)
        (both (a.set (forward c.d i) wk ha)
          (b.set (inverse c.d i) (inverseValue gold i wk) hb)) 9) := by
  have fit := (Nat.succ_le_iff.mpr hi).trans_lt (c.fits h)
  have g := c.guard i wk (both a b)
  rw [ite_eq_left hi] at g
  have forwardPath := (g.trans (c.check i wk a b h ha)).trans (c.write i wk a b ha)
  have before := forwardPath.trans (c.address i wk _ h hi)
  by_cases z : i = 0
  · subst i
    rw [ite_eq_left rfl] at before
    exact (before.trans (c.zero wk _ b hb)).trans (c.next _ _ _ fit)
  rw [ite_eq_right z] at before
  rw [cost,ite_eq_right z]
  exact (before.trans (c.neg i wk _ b hb z hw)).trans (c.next _ _ _ fit)

def fuel : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,j => cost j + fuel k (j+1)

def done (v : V) : Frame := ⟨11,[(p.locals.length,v)],()⟩

end Context

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
