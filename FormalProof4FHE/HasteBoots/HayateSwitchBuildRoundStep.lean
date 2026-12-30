module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildPower

@[expose] public section
/-! The Miller–Rabin squaring loop counts up in the release body.
Relate its index and wrapping subtraction to the remaining budget. -/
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

theorem sub_one (k : ℕ) (pos : 0 < k) (fit : k < radix) :
    (k+2^64-1)%2^64 = k-1 := by
  change k < 2^64 at fit
  rw [show k+2^64-1 = k-1+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def modCalls : Action
  | 914,[s,x,k] => exp s x k
  | 936,[s,x,y] => times s x y
  | 968,[s] => readDivisor s
  | _,_ => none

attribute [local irreducible] exp times readDivisor

namespace Round
open ConcreteNTTInitializedSearch (power multiply_lt)
open ConcreteNTTMillerRabinRound (squares)

abbrev vm := Code.plain modCalls
abbrev p := Code.roundTest

variable (d : State) (s i x : ℕ)

def row (pc : ℕ) : Frame :=
  ⟨pc,[(1,divisor d),(2,.word s),(5,.word x),(9,.word (d.divisor.val-1)),(17,.word i)],()⟩

theorem guard (pos : 0 < s) (fit : s < radix) :
    Path vm p (row d s i x 11) 1 (row d s i x (if i < s-1 then 12 else 13)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (i < (s+2^64-1)%2^64) then 12 else 13)
    ((row d s i x 11).before vm p b 0))
  rw [sub_one s pos fit]
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

abbrev squared := ConcreteNTTInitializedSearch.multiply d x x

theorem step (hx : x < radix) :
    Path vm p (row d s i x 12) 2
      (row d s i (squared d x) (if squared d x = d.divisor.val-1 then 16 else 17)) := by
  intro b
  let e := row d s i x 12
  let m := e.before vm p b 0
  have h : vm.run p (e.start b) 1 =
      Code.resume 22 15 ((times (divisor d) (.word x) (.word x)).map (·,m)) := rfl
  rw [Machine.run_add _ 1 1,h,times_nat d hx hx]
  let n := (Entry.mk 15 [] ()).before vm p (m.write 22 (.word (squared d x))).slots 0
  change Entry.has _ (Progress.atBlock (if decide (squared d x = d.divisor.val-1) then 16 else 17) n)
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem next (hi : i+1 < radix) :
    Path vm p (row d s i x 17) 1 (row d s (i+1) x 11) := by
  intro b
  have h : Path vm p (row d s i x 17) 1 (row d s ((i+1)%radix) x 11) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [Nat.mod_eq_of_lt hi] at h
  exact h b

theorem no : Returns vm p (row d s i x 13) (.flag false) := fun _ => ⟨2,rfl⟩

theorem yes : Returns vm p (row d s i x 16) (.flag true) := fun _ => ⟨1,rfl⟩

attribute [local irreducible] row

theorem chain (pos : 0 < s) (fit : s < radix) (k : ℕ) (hi : i+k = s-1) (hx : x < radix) :
    Returns vm p (row d s i x 11) (.flag (squares d k x)) := by
  induction k generalizing i x with
  | zero =>
    have h := guard d s i x pos fit
    rw [ite_eq_right (by omega : ¬ i < s-1)] at h
    exact (no d s i x).after h
  | succ k ih =>
    have h := guard d s i x pos fit
    rw [ite_eq_left (by omega : i < s-1)] at h
    have steps := Round.step d s i x hx
    have path := Code.Path.trans h steps
    rw [squares]
    unfold squared at path
    by_cases eq : squared d x = d.divisor.val-1
    · rw [ite_eq_left eq] at path ⊢
      exact (yes d s i _).after path
    rw [ite_eq_right eq] at path ⊢
    exact (ih (i+1) _ (by omega) (multiply_lt d x x)).after
      (path.trans (next d s i _ (by omega)))

end Round

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
