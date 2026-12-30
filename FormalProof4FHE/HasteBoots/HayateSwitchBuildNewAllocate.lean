module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewRoot

@[expose] public section
/-! Check the three allocations and the empty Shoup records
selected by the Goldilocks cutover. Track both unconditional root-power
writes through the aligned-box mutable references. -/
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

structure Params where
  n : ℕ
  w : Limb

namespace Params
variable (s : Params)

def fixed : Live Unit :=
  [(1,.word s.n),(2,modulus),(3,divisor gold),(20,.word 64),(22,limb s.w)]

def buffers (x a b : V) : Live Unit :=
  s.fixed ++ [(24,x),(28,a),(31,b),(34,zeroes 0),(35,zeroes 0),(36,zeroes 0)]

def row (pc : ℕ) (v : V) (extra : Live Unit := []) : Frame :=
  ⟨pc,extra ++ s.buffers v (zeroes s.n) (zeroes s.n),()⟩

theorem allocate (fit : 2*s.n < radix) :
    Path vm p (opened s.n s.w) 15 (s.row 61 (array (Array.replicate (2*s.n) 0))) := by
  rw [array_zero,← Nat.mod_eq_of_lt fit,Nat.mul_comm]
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def ready (a : Array Limb) (pc : ℕ) (extra : Live Unit := []) :=
  s.row pc (array a) ((154,limb s.w)::extra)

theorem first_bound (a : Array Limb) (h : 0 < a.size) :
    Path vm p (s.row 61 (array a)) 2
      (s.ready a 68 [(155,.ptr 24),(157,.word 0)]) := by
  intro b
  let e := s.row 61 (array a)
  let m := e.before vm p b 1
  change Entry.has _ (if decide (0 < a.size) = true then Progress.atBlock 68 m else .stopped)
  rw [decide_eq_true h,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first_set (a : Array Limb) (h : 0 < a.size) :
    Path vm p (s.ready a 68 [(155,.ptr 24),(157,.word 0)]) 1
      (s.ready (a.set 0 1 h) 72 [(161,limb s.w),(162,.ptr 24)]) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact set_eq a 0 1 h

theorem second_bound (a : Array Limb) (h : 1 < a.size) :
    Path vm p (s.ready a 72 [(161,limb s.w),(162,.ptr 24)]) 1
      (s.ready a 75 [(161,limb s.w),(162,.ptr 24),(164,.word 1)]) := by
  intro b
  let e := s.ready a 72 [(161,limb s.w),(162,.ptr 24)]
  let m := e.before vm p b 0
  change Entry.has _ (if decide (1 < a.size) = true then Progress.atBlock 75 m else .stopped)
  rw [decide_eq_true h,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem second_set (a : Array Limb) (h : 1 < a.size) :
    Path vm p (s.ready a 75 [(161,limb s.w),(162,.ptr 24),(164,.word 1)]) 1
      (s.ready (a.set 1 s.w h) 77 [(173,.ptr 24)]) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact set_eq a 1 s.w h

end Params

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
