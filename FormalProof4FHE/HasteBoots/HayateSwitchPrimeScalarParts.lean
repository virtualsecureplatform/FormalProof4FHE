module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeScalar

@[expose] public section
/-! The scalar branch uses one 128-bit product and explicit casts.
The low correction can skip one instruction, so the two paths have
different lengths at their common continuation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

open NativeGoldArithmetic (WideWord low highHigh highLow mulWide)
open NativeGoldSolinas (raw low2 product reduceRaw)

namespace Scalar
abbrev body := Code.singleTimes
abbrev PathTo := Path vm body
abbrev Done := Total vm body

def wide (x y : Word) := mulWide (raw x) (raw y)
def half (n : ℕ) := (n >>> 64) % 2^64
def head (z : WideWord) : Frame :=
  ⟨2,[(4,.word goldilocksModulus),(10,.word (low z)),(15,.word (highLow z)),
    (17,.word (highHigh z)),(20,.word (sub64 (low z) (highHigh z)))],()⟩

def mid (z : WideWord) : Frame :=
  ⟨7,[(4,.word goldilocksModulus),(15,.word (highLow z)),(20,.word (low2 z))],()⟩

def result (z : WideWord) := add64 (low2 z) (product z)

def added (z : WideWord) : Frame :=
  ⟨9,[(4,.word goldilocksModulus),(29,.word (product z)),(32,.word (result z))],()⟩

theorem half_eq (z : WideWord) : half z.val = z.val / 2^64 := by
  rw [half,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by have := z.isLt; omega)]

theorem enter (x y : Word) :
    (head (wide x y)).has (Code.invoke vm body 1 (args x y) ()) := by
  let z := wide x y
  let q := (x.val*y.val) % 2^128
  have eq : q = z.val := Nat.mod_eq_of_lt z.isLt
  have h : shr32 (half q &&& 0xffffffff00000000) = highHigh z := by
    rw [eq,half_eq,Reduce.upper]
  have l : q % 2^64 = low z := congrArg (· % 2^64) eq
  refine ⟨rfl,rfl,rfl,congrArg Cell.word l,?_,congrArg Cell.word h,?_,trivial⟩
  · change Cell.word (half q &&& 0xffffffff) = Cell.word (highLow z)
    rw [eq,half_eq,Reduce.middle]
  · change Cell.word (sub64 (q % 2^64) (shr32 (half q &&& 0xffffffff00000000))) = _
    rw [l,h]

theorem branch (z : WideWord) (b : Bank Data) :
    vm.run body ((head z).start b) 1 =
      Progress.atBlock (if decide (highHigh z > low z) then 3 else 4)
        ((head z).before vm body b 0) := rfl

theorem borrow (z : WideWord) (h : low z < highHigh z) : PathTo (head z) 3 (mid z) := by
  intro b
  rw [show 3 = 1+2 from rfl,Machine.run_add,branch,decide_eq_true h,ite_eq_left rfl]
  rw [mid,low2,ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem keep (z : WideWord) (h : ¬ low z < highHigh z) : PathTo (head z) 2 (mid z) := by
  intro b
  rw [show 2 = 1+1 from rfl,Machine.run_add,branch,decide_eq_false h,ite_eq_right (by decide)]
  rw [mid,low2,ite_eq_right h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem add_middle (z : WideWord) : PathTo (mid z) 1 (added z) := by
  intro b
  rw [added,result,← Reduce.middle_term]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Scalar

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
