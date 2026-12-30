module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewIterator

@[expose] public section
/-! After writing 1 and the selected root, run exactly the
remaining iterator steps. The completed allocation equals the word
constructor array, element for element. -/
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

namespace Params
variable (s : Params)

attribute [local irreducible] loop pending row

theorem fill (a : Array Limb) (i : ℕ) (wk : Limb) (k : ℕ) (out : Array Limb)
    (len : i+k = a.size)
    (built : ConcreteNTTRootPowerArray.fill gold s.w k i wk a = some out) :
    Path vm p (s.loop a i wk) (4*k+2) (s.row 89 (array out)) := by
  induction k generalizing i wk a with
  | zero =>
    rw [ConcreteNTTRootPowerArray.fill] at built
    cases built
    exact s.exhausted out i wk (by omega)
  | succ k ih =>
    have hi : i < a.size := by omega
    rw [ConcreteNTTRootPowerArray.fill,dite_eq_left hi] at built
    have now := (s.yield_word a i wk hi).trans (s.store a i wk hi)
    rw [show 4*(k+1)+2 = (2+2)+(4*k+2) by omega]
    exact now.trans (ih _ _ _ (by rw [Array.size_set]; omega) built)

theorem powers (lo : 2 ≤ 2*s.n) (fit : 2*s.n < radix) (out : Array Limb)
    (built : ConcreteNTTRootPowerArray.build gold (2*s.n) s.w = some out) :
    Path vm p (opened s.n s.w) (15+2+1+1+1+4+(4*(2*s.n-2)+2)) (s.row 89 (array out)) := by
  let a : Array Limb := Array.replicate (2*s.n) 0
  have h0 : 0 < a.size := by rw [show a.size = 2*s.n from Array.size_replicate]; omega
  let b := a.set 0 1 h0
  have h1 : 1 < b.size := by
    simp only [b,a,Array.size_set,Array.size_replicate]
    omega
  let c := b.set 1 s.w h1
  have hc : c.size = 2*s.n := by simp only [c,b,a,Array.size_set,Array.size_replicate]
  have h := (s.allocate fit).trans (s.first_bound a h0)
  have h' := (h.trans (s.first_set a h0)).trans (s.second_bound b h1)
  have start := (h'.trans (s.second_set b h1)).trans (s.iter c (by omega))
  rw [ConcreteNTTRootPowerArray.build,dite_eq_left lo] at built
  exact start.trans (s.fill c 2 s.w _ out (by omega) built)

end Params

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
