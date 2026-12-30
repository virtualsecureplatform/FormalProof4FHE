module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeCutoff

@[expose] public section
/-! For a transform above the cutoff, establish the shapes and
bounds for the two children, including the half-index arithmetic
in the source's usize operations. -/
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

namespace Node
open NativeGoldNtt (stage breadth depthFirst)
variable (s : Node) (r : ℕ) (x : Row)

structure Big : Prop extends s.Valid where
  log_eq : s.log = r+1
  large : 10 < s.log

def left : Node := ⟨r,s.depth+1,s.half*2,s.base,s.tw⟩
def right : Node := ⟨r,s.depth+1,s.half*2+1,s.base+2^r,s.tw⟩

theorem half_size (h : s.Big r) : s.n = 2*2^r := by rw [n,h.log_eq,pow_succ']

theorem parent_index (h : s.Big r) : s.index r = 2^s.depth+s.half :=
  (congrArg s.start h.log_eq.symm).trans s.first_start

theorem children (h : s.Big r) :
    (s.left r).cap = s.cap ∧ (s.right r).cap = s.cap := by
  have e : r+(s.depth+1) = s.log+s.depth := by have := h.log_eq; omega
  simp [cap,left,right,e]

theorem child_valid (h : s.Big r) : (s.left r).Valid ∧ (s.right r).Valid := by
  obtain ⟨a,b⟩ := s.children r h
  have e := h.log_eq
  have hi := h.max
  have lo := h.large
  have d := h.range
  have f := h.fits
  have p := h.aligned
  have m : 2^r % 8 = 0 := multiple (a := 3) (b := r) (by omega)
  rw [s.half_size r h] at f
  constructor
  · refine ⟨?_,?_,?_,p,?_,h.len.trans a.symm⟩
    all_goals simp only [a,left,n,pow_succ] at *; omega
  · refine ⟨?_,?_,?_,?_,?_,h.len.trans b.symm⟩
    all_goals simp only [b,right,n,pow_succ] at *; omega

theorem increments (h : s.Valid) :
    (s.depth+1)%2^64 = s.depth+1 ∧
    (s.half*2)%2^64 = s.half*2 ∧
    ((s.half*2)%2^64+1)%2^64 = s.half*2+1 := by
  have max := h.max
  have t := h.range
  have small : 2^s.depth ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (show s.depth+1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show s.half*2 < 2^64 by omega),
      Nat.mod_eq_of_lt (show s.half*2+1 < 2^64 by omega)]
  exact ⟨rfl,rfl,rfl⟩

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
