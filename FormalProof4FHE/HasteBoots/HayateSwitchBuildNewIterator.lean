module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewAllocate

@[expose] public section
/-! Trace the root_powers[2..] iterator. Each Some branch
updates the address returned by next and advances both the accumulator
and the iterator, with no writes at exhaustion. -/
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

def iterator (n i : ℕ) : V := .iter n (fun j => .subptr 24 [j]) i

def loop (a : Array Limb) (i : ℕ) (wk : Limb) :=
  s.row 85 (array a) [(154,limb wk),(176,iterator a.size i)]

theorem iter (a : Array Limb) (h : 2 ≤ a.size) :
    Path vm p (s.ready a 77 [(173,.ptr 24)]) 4 (s.loop a 2 s.w) := by
  intro b
  let e := s.ready a 77 [(173,.ptr 24)]
  let m := e.before vm p b 0
  let v := triple (.ptr 24) (.word a.size) (.word 2)
  have t : vm.run p (e.start b) 1 =
      Code.resume 171 79 (if 2 ≤ a.size then some (v,m) else none) := rfl
  rw [Machine.run_add _ 1 3,t,ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def step (m : Mem) (n i : ℕ) : Option (V × Mem) :=
  if i < n then
    some (.present (.subptr 24 [i]),m.write 176 (iterator n (i+1)))
  else some (.absent,m)

variable (a : Array Limb) (i : ℕ) (wk : Limb)

theorem read (b : Bank Unit) : vm.run p ((s.loop a i wk).start b) 1 =
    Code.resume 177 87 (step ((s.loop a i wk).before vm p b 0) a.size i) := rfl

theorem exhausted (hi : a.size ≤ i) :
    Path vm p (s.loop a i wk) 2 (s.row 89 (array a)) := by
  intro b
  rw [Machine.run_add _ 1 1,s.read,step,ite_eq_right (not_lt.mpr hi)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def pending :=
  s.row 90 (array a) [(154,limb wk),(176,iterator a.size (i+1)),
    (177,.present (.subptr 24 [i]))]

theorem yield_word (hi : i < a.size) : Path vm p (s.loop a i wk) 2 (s.pending a i wk) := by
  intro b
  rw [Machine.run_add _ 1 1,s.read,step,ite_eq_left hi]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] rem

theorem store (hi : i < a.size) :
    Path vm p (s.pending a i wk) 2
      (s.loop (a.set i (mulMod gold wk s.w) hi) (i+1) (mulMod gold wk s.w)) := by
  intro b
  let e := s.pending a i wk
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 182 94 ((rem (.wide (wk.val*s.w.val%2^128)) (divisor gold)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,h,rem_product,loop,Array.size_set]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact set_eq a i (mulMod gold wk s.w) hi

end Params

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
