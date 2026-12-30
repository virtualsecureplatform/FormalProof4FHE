module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildSquareLoop

@[expose] public section
/-! Trace the three initial powers, including the exact division
by two, and the finite exit of the square-root loop. -/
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

namespace Sqrt
open ConcreteNTTInitializedSearch (search search_le multiply_lt power power_lt)
open ConcreteNTTInitializedSquareRoot (loop sqrt)

def execute (d q s z n : V) := (run vm p [d,q,s,z,n]).map maybe

variable (d : State) (q s z n : ℕ)

def initial : Stage := ⟨d,s,power d z q,power d n q,power d n ((q+1)/2)⟩

attribute [local irreducible] exp

theorem enter (hq : q+1 < radix) (hz : z < radix) (hn : n < radix) :
    ((initial d q s z n).row 9).has
      (Code.invoke vm p 5 [divisor d,.word q,.word s,.word z,.word n] ()) := by
  let xs := [divisor d,.word q,.word s,.word z,.word n]
  let m0 := Code.args xs ()
  have small : q < radix := by omega
  have half : (q+1)/2 < radix := by omega
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 7 (.word (power d z q))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 7 2 ((exp (divisor d) (.word z) (.word q)).map (·,u0)) = _
    rw [exp_nat d hz small]
    rfl
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 11 (.word (power d n q))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 11 4 ((exp (divisor d) (.word n) (.word q)).map (·,u1)) = _
    rw [exp_nat d hn small]
    rfl
  let u2 := (Entry.mk 4 [] ()).before vm p m2.slots 1
  let m3 := u2.write 15 (.word (power d n ((q+1)/2)))
  have h3 : Code.invoke vm p 4 xs () = .atBlock 8 m3 := by
    rw [Code.invoke_add _ _ 2 2,h2]
    change Code.resume 15 8 ((exp (divisor d) (.word n) (.word (((q+1)%radix)/2))).map (·,u2)) = _
    rw [Nat.mod_eq_of_lt hq,exp_nat d hn half]
    rfl
  rw [Code.invoke_add _ _ 4 1,h3]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem execute_eq (hq : q+1 < radix) (hs : s ≤ 64) (hz : z < radix) (hn : n < radix) :
    execute (divisor d) (.word q) (.word s) (.word z) (.word n) = answer (sqrt d q s z n) := by
  have ok : (initial d q s z n).Valid :=
    ⟨hs,power_lt _ _ _,power_lt _ _ _,power_lt _ _ _⟩
  exact ((initial d q s z n).run_loop ok).start (enter d q s z n hq hz hn)

end Sqrt

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
