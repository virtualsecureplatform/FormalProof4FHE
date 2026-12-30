module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRun
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildProduct

@[expose] public section
/-! Paths from the exponent guard to multiplication, accumulator
selection and a square followed by integer halving. -/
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

attribute [local irreducible] times

namespace Power

def ops : Action
  | 936,[s,x,y] => times s x y
  | _,_ => none

abbrev vm := Code.plain ops
abbrev p := Code.expMod

variable (s : State) (k : ℕ) (x y : Limb)
def row (pc : ℕ) : Frame :=
  ⟨pc,[(1,divisor s),(6,.word k),(7,limb y),(8,limb x)],()⟩

theorem test : Path vm p (row s k x y 3) 1 (row s k x y (if 1 < k then 4 else 5)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (k > 1) then 4 else 5)
    ((row s k x y 3).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem finish : Returns vm p (row s k x y 5) (limb (mulMod s x y)) := by
  intro b
  let e := row s k x y 5
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 0 9 ((times (divisor s) (limb x) (limb y)).map (·,m)) := rfl
  refine ⟨1+1,?_⟩
  rw [Machine.run_add,h,times_eq]
  rfl

theorem odd : Path vm p (row s k x y 4) 2 (row s k x y (if k%2 = 1 then 10 else 11)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (k%2 = 1) then 10 else 11)
    ((row s k x y 4).before vm p b 1))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem accumulate :
    Path vm p (row s k x y 10) 2 (row s k x (mulMod s x y) 14) := by
  intro b
  let e := row s k x y 10
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 15 13 ((times (divisor s) (limb x) (limb y)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,h,times_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem skip : Path vm p (row s k x y 11) 1 (row s k x y 14) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem square :
    Path vm p (row s k x y 14) 3 (row s (k/2) (mulMod s x x) y 3) := by
  intro b
  let e := row s k x y 14
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 19 16 ((times (divisor s) (limb x) (limb x)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 2,h,times_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Power

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
