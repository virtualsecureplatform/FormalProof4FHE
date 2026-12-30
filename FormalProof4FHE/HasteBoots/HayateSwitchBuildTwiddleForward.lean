module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddle

@[expose] public section
/-! Check the forward bit-reversed index and its bounds test,
write the raw word, and keep both slices live. -/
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

attribute [local irreducible] reverse

theorem guard (v : V) :
    Path vm p (c.row i wk v 9) 1 (c.row i wk v (if i < 2^c.d then 10 else 11)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (i < 2^c.d) then 10 else 11)
    ((c.row i wk v 9).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def fw (v : V) :=
  c.row i wk v 15 [(23,limb wk),(24,.word (forward c.d i))]

theorem check (a b : Array Limb) (h : c.Valid) (ha : forward c.d i < a.size) :
    Path vm p (c.row i wk (both a b) 10) 2 (c.fw i wk (both a b)) := by
  intro bank
  let e := c.row i wk (both a b) 10
  let m := e.before vm p bank 0
  have t : vm.run p (e.start bank) 1 =
      Code.resume 20 13 ((reverse (.word c.d) (.word i)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,t,reverse_eq _ _ h.lo (Nat.le_of_succ_le h.hi.le)]
  let n := (Entry.mk 13 [] ()).before vm p (m.write 20 (.word (forward c.d i))).slots 0
  change Entry.has _ (if decide (forward c.d i < a.size) = true then
    Progress.atBlock 15 n else .stopped)
  rw [decide_eq_true ha,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def minus (n i : ℕ) := (n+radix-i)%radix
def opposite (v : V) := c.row i wk v 17
  [(29,.word c.d),(31,.word (minus (2^c.d) i)),(34,.word (2^c.d))]

theorem write (a b : Array Limb) (ha : forward c.d i < a.size) :
    Path vm p (c.fw i wk (both a b)) 1
      (c.opposite i wk (both (a.set (forward c.d i) wk ha) b)) := by
  intro bank
  let e := c.fw i wk (both a b)
  let m := e.before vm p bank 0
  have nz : ¬ 2^c.d = 0 := by positivity
  change Entry.has _ (if decide (2^c.d = 0) = false then Progress.atBlock 17 m else .stopped)
  rw [decide_eq_false nz,ite_eq_left rfl]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact left_set a (array b) _ wk ha

end Context

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
