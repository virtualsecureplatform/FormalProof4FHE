module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddleForward

@[expose] public section
/-! The inverse address is the bit reversal of (n-i) mod n.
Check both writes, including the separate unnegated element at index zero. -/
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

namespace Twiddle
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTTwiddleIndices (forward inverse)
open ConcreteNTTTwiddleArray (inverseValue)
open ConcreteNTTDiv64Initialization (mulMod)

namespace Context
variable (c : Context) (i : ℕ) (wk : Limb)

attribute [local irreducible] reverse

theorem minus_eq {n j : ℕ} (hi : j ≤ n) (fit : n < radix) :
    minus n j = n-j := by
  unfold minus
  rw [show n+radix-j = n-j+radix by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt fit)]

def inv (v : V) (pc : ℕ) := c.row i wk v pc [(28,.word (inverse c.d i))]

theorem address (v : V) (h : c.Valid) (hi : i < 2^c.d) :
    Path vm p (c.opposite i wk v) 2
      (c.inv i wk v (if i = 0 then 20 else 21)) := by
  intro b
  let e := c.opposite i wk v
  let m := e.before vm p b 0
  have nz : ¬ 2^c.d = 0 := by positivity
  have start : vm.run p (e.start b) 1 =
      Code.resume 28 19 ((reverse (.word c.d)
        (if 2^c.d = 0 then .empty else .word (minus (2^c.d) i % 2^c.d))).map (·,m)) := rfl
  rw [ite_eq_right nz,minus_eq hi.le (c.fits h),reverse_eq _ _ h.lo (Nat.le_of_succ_le h.hi.le)]
    at start
  rw [Machine.run_add _ 1 1,start]
  let n := (Entry.mk 19 [] ()).before vm p (m.write 28 (.word (inverse c.d i))).slots 0
  change Entry.has _ (Progress.atBlock (if decide (i = 0) then 20 else 21) n)
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem zero (a b : Array Limb) (hb : inverse c.d 0 < b.size) :
    Path vm p (c.inv 0 wk (both a b) 20) 2
      (c.row 0 wk (both a (b.set (inverse c.d 0) wk hb)) 26) := by
  intro bank
  let e := c.inv 0 wk (both a b) 20
  let m := e.before vm p bank 0
  have t : vm.run p (e.start bank) 1 =
      if decide (inverse c.d 0 < b.size) = true then .atBlock 23 m else .stopped := rfl
  rw [Machine.run_add _ 1 1,t,decide_eq_true hb,ite_eq_left rfl]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact right_set (array a) b _ wk hb

theorem neg (a b : Array Limb) (hb : inverse c.d i < b.size)
    (hi : i ≠ 0) (hw : wk.val < goldilocksModulus) :
    Path vm p (c.inv i wk (both a b) 21) 3
      (c.row i wk (both a (b.set (inverse c.d i) (inverseValue gold i wk) hb)) 26) := by
  intro bank
  let e := c.inv i wk (both a b) 21
  let m := e.before vm p bank 1
  have t : vm.run p (e.start bank) 2 =
      if decide (inverse c.d i < b.size) = true then .atBlock 28 m else .stopped := rfl
  rw [Machine.run_add _ 2 1,t,decide_eq_true hb,ite_eq_left rfl]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  have eq : Cell.word (X := Unit) (minus goldilocksModulus wk.val) =
      limb (inverseValue gold i wk) := by
    rw [minus_eq hw.le (by decide),limb,ConcreteNTTTwiddleArray.inverseValue_value,
      ite_eq_right hi]
    rfl
  change (both a b).replace [1,inverse c.d i] (.word (minus goldilocksModulus wk.val)) = _
  rw [eq]
  exact right_set (array a) b _ _ hb

end Context

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
