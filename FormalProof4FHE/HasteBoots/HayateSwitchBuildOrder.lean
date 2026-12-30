module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildOutput
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildGate
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeSearch

@[expose] public section
/-! Execute get_q_s64 on the exact Goldilocks divisor and
recover the odd part and its multiplicity as two u64 values. -/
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

namespace Order

def vm := Code.plain modCalls
def p := Code.splitOrder

def split (s : V) := (run vm p [s]).map pair
def row (pc k q : ℕ) : Frame := ⟨pc,[(4,.word q),(6,.word k)],()⟩

attribute [local irreducible] readDivisor

theorem enter : (row 3 0 (oddPart*2^32)).has (Code.invoke vm p 2 [divisor gold] ()) := by
  let m := Code.before vm p 0 [divisor gold] ()
  have h : Code.invoke vm p 1 [divisor gold] () =
      Code.resume 2 2 ((readDivisor (divisor gold)).map (·,m)) := rfl
  rw [Code.invoke_add _ _ 1 1,h,readDivisor_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem half (k q : ℕ) (hk : k < 32) :
    Path vm p (row 3 k (q*2)) 4 (row 3 (k+1) q) := by
  let e := row 3 k (q*2)
  have first : Path vm p e 2 (row 6 k (q*2)) := by
    intro b
    change Entry.has _ (Progress.atBlock (if decide ((q*2)%2 = 0) then 6 else 7)
      (e.before vm p b 1))
    rw [Nat.mul_mod_left _ _,decide_eq_true rfl,ite_eq_left rfl]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  have t : Path vm p (row 6 k (q*2)) 2 (row 3 ((k+1)%radix) (q*2/2)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩
  have f : k+1 < radix := lt_of_le_of_lt (Nat.succ_le_iff.mpr hk) (by decide)
  rw [Nat.mod_eq_of_lt f,Nat.mul_div_cancel _ (by decide)] at t
  exact first.trans t

def result : V := .pair (.word oddPart) (.word 32)

theorem last : Output vm p (row 3 32 oddPart) pair (some result) := fun _ => ⟨3,rfl⟩

attribute [local irreducible] row

theorem factor (i k : ℕ) (h : i+k = 32) :
    Output vm p (row 3 i (oddPart*2^k)) pair (some result) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one,show i = 32 by omega]
    exact last
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc]
    exact (ih _ (by omega)).after (half i _ (by omega))

theorem split_eq : split (divisor gold) = some result := (factor 0 32 rfl).start enter

end Order

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
