module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeNode

@[expose] public section
/-! The stage counters fit in usize. Account for the wrapping
shift, both wrapping multiplications, the final unused doubled twiddle
offset, and the different stopping tests. -/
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

def scale := 2^(s.log-r)
def start := s.scale r*2^s.depth+s.half*s.scale r
def sizeAt : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k

def counter : Pass :=
  ⟨s.cap,s.base,s.n,s.tw.length,s.start r,sizeAt r,s.scale r,wordAt s.tw,x,x⟩

def shift := (((1 <<< (s.depth%64))%2^64)+(s.half*1)%2^64)%2^64

theorem depth_lt (h : s.Valid) : s.depth < 64 := by have := h.max; omega

theorem first_scale : s.scale s.log = 1 := by simp [scale]
theorem first_start : s.start s.log = 2^s.depth+s.half := by simp [start,first_scale]

theorem first_size (h : s.Valid) : s.n/2 = sizeAt s.log := by
  have lo := h.min
  unfold n
  cases s.log with
  | zero => simp [sizeAt]
  | succ d => rw [sizeAt,pow_succ,Nat.mul_div_cancel _ (by decide)]

theorem scale_lt (h : s.Valid) : s.scale r < 2^64 :=
  Nat.pow_lt_pow_right (by decide) (by have := h.max; omega)

theorem start_lt (h : s.Valid) : s.start r < 2^64 := by
  have f := Nat.mul_lt_mul_of_pos_right h.range (show 0 < s.scale r by unfold scale; positivity)
  rw [Nat.mul_comm (2^s.depth)] at f
  have e : s.scale r*2^s.depth*2 = 2^(s.log-r+s.depth+1) := by rw [pow_succ,pow_add,scale]
  have bound : 2^(s.log-r+s.depth+1) < 2^64 :=
    Nat.pow_lt_pow_right (by decide) (by have := h.max; omega)
  unfold start
  omega

theorem shift_eq (h : s.Valid) : s.shift = 2^s.depth+s.half := by
  have w := s.depth_lt h
  have bound := s.start_lt s.log h
  rw [s.first_start] at bound
  rw [shift,Nat.mod_eq_of_lt w,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_one,
    Nat.mod_eq_of_lt (show 2^s.depth < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.half < 2^64 from lt_of_le_of_lt (Nat.le_add_left _ _) bound),Nat.mod_eq_of_lt bound]

theorem next_scale (h : s.Valid) (lt : r < s.log) : s.count r*2%2^64 = s.scale r := by
  have e : s.count r*2 = s.scale r := by
    rw [count,scale,← pow_succ,show s.log-(r+1)+1 = s.log-r by omega]
  rw [e,Nat.mod_eq_of_lt (s.scale_lt r h)]

theorem next_start (h : s.Valid) (lt : r < s.log) : s.index r*2%2^64 = s.start r := by
  have e : s.count r*2 = s.scale r := by
    rw [count,scale,← pow_succ,show s.log-(r+1)+1 = s.log-r by omega]
  have d : s.index r*2 = s.start r := by
    rw [index,start,← e]
    ring
  rw [d,Nat.mod_eq_of_lt (s.start_lt r h)]

theorem next_size : 2^r/2 = sizeAt r := by
  cases r with
  | zero => rfl
  | succ d => rw [sizeAt,pow_succ,Nat.mul_div_cancel _ (by decide)]

theorem step_scalar (lt : r < s.log) : s.count r < s.n := by
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem step_four (lo : 2 ≤ r) (lt : r < s.log) : s.count r < s.n/4 := by
  have e : s.n/4 = 2^(s.log-2) := by
    have d : s.n = 2^(s.log-2)*4 := by
      rw [show 4 = (2:ℕ)^2 by rfl,← pow_add,Nat.sub_add_cancel (by omega)]
      rfl
    rw [d,Nat.mul_div_cancel _ (by decide)]
  rw [e]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem tail_count (h : s.Valid) : s.count 1 = s.n/4 := by
  have e : s.n = s.count 1*4 := by
    rw [← s.size 1 (by have := h.min; omega),Nat.mul_comm]
    rfl
  rw [e,Nat.mul_div_cancel _ (by decide)]

end Node

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
