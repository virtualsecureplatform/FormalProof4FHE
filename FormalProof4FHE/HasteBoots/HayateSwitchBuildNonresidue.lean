module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildOrder

@[expose] public section
/-! Connect the search from candidate 2 to the initialized
nonresidue function, including exhaustion. Every increment fits in u64. -/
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

namespace Nonresidue
open ConcreteNTTInitializedSearch (power)
open ConcreteNTTInitializedRootConstruction (nonresidue)

def vm := Code.plain modCalls
def p := Code.nonSquare
def pick (d : V) := (run vm p [d]).map maybe

def value : Option ℕ → V
  | none => .absent
  | some n => .present (.word n)

attribute [local irreducible] exp readDivisor

variable (d : State) (i : ℕ)
def row (pc : ℕ) : Frame :=
  ⟨pc,[(1,divisor d),(2,limb d.divisor),(4,.word i)],()⟩

def exponent := (d.divisor.val-1)/2

theorem enter : (row d 2 3).has (Code.invoke vm p 2 [divisor d] ()) := by
  let m := Code.before vm p 0 [divisor d] ()
  have h : Code.invoke vm p 1 [divisor d] () =
      Code.resume 2 2 ((readDivisor (divisor d)).map (·,m)) := rfl
  rw [Code.invoke_add _ _ 1 1,h,readDivisor_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem guard :
    Path vm p (row d i 3) 1 (row d i (if i < d.divisor.val then 4 else 5)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (i < d.divisor.val) then 4 else 5)
    ((row d i 3).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem probe (hi : i < d.divisor.val) :
    Path vm p (row d i 4) 3
      (row d i (if power d i (exponent d) = d.divisor.val-1 then 10 else 11)) := by
  intro b
  let e := row d i 4
  let m := e.before vm p b 1
  have fit := d.divisor.isLt
  have pos : 0 < d.divisor.val := by omega
  have small : (d.divisor.val-1)/2 < radix := by omega
  have h : vm.run p (e.start b) 2 =
      Code.resume 9 9 ((exp (divisor d) (.word i)
        (.word (((d.divisor.val+2^64-1)%2^64)/2))).map (·,m)) := rfl
  rw [sub_one _ pos fit,exp_nat d (hi.trans fit) small] at h
  rw [Machine.run_add _ 2 1,h]
  let z := power d i (exponent d)
  let n := (Entry.mk 9 [] ()).before vm p (m.write 9 (.word z)).slots 0
  change Entry.has _ (Progress.atBlock
    (if decide (z = (d.divisor.val+2^64-1)%2^64) then 10 else 11) n)
  rw [sub_one _ pos fit]
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem advance (hi : i < d.divisor.val) :
    Path vm p (row d i 11) 1 (row d (i+1) 3) := by
  have h : Path vm p (row d i 11) 1 (row d ((i+1)%radix) 3) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rwa [Nat.mod_eq_of_lt ((Nat.succ_le_iff.mpr hi).trans_lt d.divisor.isLt)] at h

theorem someValue : Output vm p (row d i 10) maybe (some (value (some i))) :=
  fun _ => ⟨1,rfl⟩

theorem noneValue : Output vm p (row d i 5) maybe (some (value none)) :=
  fun _ => ⟨1,rfl⟩

attribute [local irreducible] row

theorem search (k : ℕ) (hi : i+k = d.divisor.val) :
    Output vm p (row d i 3) maybe (some (value (nonresidue d (exponent d) k i))) := by
  induction k generalizing i with
  | zero =>
    have h := guard d i
    rw [ite_eq_right (by omega : ¬ i < d.divisor.val)] at h
    exact (noneValue d i).after h
  | succ k ih =>
    have lt : i < d.divisor.val := by omega
    have h := guard d i
    rw [ite_eq_left lt] at h
    have path := h.trans (probe d i lt)
    rw [nonresidue]
    by_cases ok : power d i (exponent d) = d.divisor.val-1
    · rw [ite_eq_left ok] at path ⊢
      exact (someValue d i).after path
    rw [ite_eq_right ok] at path ⊢
    exact (ih (i+1) (by omega)).after (path.trans (advance d i lt))

theorem pick_eq (hd : 2 ≤ d.divisor.val) :
    pick (divisor d) = some (value (nonresidue d (exponent d) (d.divisor.val-2) 2)) :=
  (search d 2 _ (by omega)).start (enter d)

end Nonresidue

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
