module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildSquareSearch

@[expose] public section
/-! On the proper-index path the subtractions and shift are in
range. Follow the precise order of the four modular calls and updates. -/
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

def shift (m i : ℕ) :=
  (1 <<< ((((m+2^64-i)%2^64+2^64-1)%2^64)%64))%2^64

theorem shift_lt {m i : ℕ} (hm : m ≤ 64) (hi : i < m) : 2^(m-i-1) < radix :=
  Nat.pow_lt_pow_right (by decide) (by omega : m-i-1 < 64)

theorem shift_eq {m i : ℕ} (hm : m ≤ 64) (hi : i < m) : shift m i = 2^(m-i-1) := by
  have small : m-i < 2^64 := by omega
  have h : (m+2^64-i)%2^64 = m-i := by
    rw [show m+2^64-i = m-i+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]
  rw [shift,h,sub_one _ (by omega) small,Nat.mod_eq_of_lt (by omega : m-i-1 < 64),
    Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt (show 2^(m-i-1) < 2^64 from shift_lt hm hi)]

namespace Stage
variable (s : Stage) (i u : ℕ)

structure Valid : Prop where
  width : s.m ≤ 64
  c : s.c < radix
  t : s.t < radix
  r : s.r < radix

def advance : Stage :=
  let b := power s.d s.c (2^(s.m-i-1))
  let c := ConcreteNTTInitializedSearch.multiply s.d b b
  ⟨s.d,i,c,ConcreteNTTInitializedSearch.multiply s.d s.t c,
    ConcreteNTTInitializedSearch.multiply s.d s.r b⟩

theorem valid (h : s.Valid) (hi : i < s.m) : (s.advance i).Valid :=
  ⟨hi.le.trans h.width,multiply_lt _ _ _,multiply_lt _ _ _,multiply_lt _ _ _⟩

attribute [local irreducible] exp times

theorem update (h : s.Valid) (hi : i < s.m) :
    Path vm p (s.finish i u 23) 5 ((s.advance i).row 9) := by
  intro bank
  let e := s.finish i u 23
  let m0 : Locals Unit Unit := ⟨writeAll bank e.live,()⟩
  let b := power s.d s.c (2^(s.m-i-1))
  let c := ConcreteNTTInitializedSearch.multiply s.d b b
  have hb : b < radix := power_lt _ _ _
  have hc : c < radix := multiply_lt _ _ _
  let u0 := (Entry.mk 23 [] ()).before vm p m0.slots 0
  let m1 := u0.write 44 (.word b)
  have h1 : vm.run p (e.start bank) 1 = .atBlock 27 m1 := by
    change Code.resume 44 27 ((exp (divisor s.d) (.word s.c) (.word (shift s.m i))).map (·,u0)) = _
    rw [shift_eq h.width hi,exp_nat s.d h.c (shift_lt h.width hi)]
    rfl
  let u1 := (Entry.mk 27 [] ()).before vm p m1.slots 0
  let m2 := u1.write 53 (.word c)
  have h2 : vm.run p (e.start bank) 2 = .atBlock 29 m2 := by
    rw [Machine.run_add _ 1 1,h1]
    change Code.resume 53 29 ((times (divisor s.d) (.word b) (.word b)).map (·,u1)) = _
    rw [times_nat s.d hb hb]
    rfl
  let u2 := (Entry.mk 29 [] ()).before vm p m2.slots 0
  let m3 := u2.write 57 (.word (ConcreteNTTInitializedSearch.multiply s.d s.t c))
  have h3 : vm.run p (e.start bank) 3 = .atBlock 31 m3 := by
    rw [Machine.run_add _ 2 1,h2]
    change Code.resume 57 31 ((times (divisor s.d) (.word s.t) (.word c)).map (·,u2)) = _
    rw [times_nat s.d h.t hc]
    rfl
  let u3 := (Entry.mk 31 [] ()).before vm p m3.slots 0
  let m4 := u3.write 61 (.word (ConcreteNTTInitializedSearch.multiply s.d s.r b))
  have h4 : vm.run p (e.start bank) 4 = .atBlock 33 m4 := by
    rw [Machine.run_add _ 3 1,h3]
    change Code.resume 61 33 ((times (divisor s.d) (.word s.r) (.word b)).map (·,u3)) = _
    rw [times_nat s.d h.r hb]
    rfl
  rw [Machine.run_add _ 4 1,h4]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Stage

end Sqrt

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
