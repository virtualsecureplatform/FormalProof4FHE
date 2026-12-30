module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRootParams

@[expose] public section
/-! The degree check, count of trailing zeros and three calls
that initialize the primitive-root loop. -/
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

namespace Root
open ConcreteNTTInitializedRootConstruction (lift construct)
open ConcreteNTTInitializedSquareRoot (sqrt)

def powerTest (n : ℕ) := decide (n = 2^n.log2)

theorem test_pow (k : ℕ) : powerTest (2^k) = true := by
  rw [powerTest,Nat.log2_two_pow,decide_eq_true rfl]

def ops : Action
  | 971,[.word n] => some (.flag (powerTest n))
  | 972,[.word n] => some (.word (count n))
  | 968,[d] => readDivisor d
  | 973,[d] => Order.split d
  | 974,[d] => Nonresidue.pick d
  | 975,[d,q,s,z,n] => Sqrt.execute d q s z n
  | _,_ => none

def vm := Code.plain ops
def p := Code.findRoot
def find (d degree : V) := (run vm p [d,degree]).map maybe

def row (d i x pc : ℕ) : Frame :=
  ⟨pc,[(1,divisor gold),(7,.word (d+1)),(11,.word x),(13,.word oddPart),
    (14,.word 32),(17,.word 7),(22,.word i)],()⟩

attribute [local irreducible] readDivisor Order.split Nonresidue.pick Sqrt.execute

theorem start (d : ℕ) (hd : d+1 < 64) :
    (row d 0 (goldilocksModulus-1) 19).has
      (Code.invoke vm p 9 [divisor gold,.word (2^(d+1))] ()) := by
  let xs := [divisor gold,.word (2^(d+1))]
  let u0 := Code.before vm p 0 xs ()
  let m1 := u0.write 3 (.flag true)
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Progress.atBlock 2 (u0.write 3 (.flag (powerTest (2^(d+1))))) = _
    rw [test_pow]
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 1
  have big : 1 < 2^(d+1) := Nat.one_lt_two_pow (by omega)
  have h2 : Code.invoke vm p 3 xs () = .atBlock 5 u1 := by
    rw [Code.invoke_add _ _ 1 2,h1]
    change Progress.atBlock (if decide (2^(d+1) > 1) then 5 else 6) u1 = _
    rw [decide_eq_true big,ite_eq_left rfl]
  let m2 := u1
  let u2 := (Entry.mk 5 [] ()).before vm p m2.slots 0
  let m3 := u2.write 7 (.word (d+1))
  have h3 : Code.invoke vm p 4 xs () = .atBlock 8 m3 := by
    rw [Code.invoke_add _ _ 3 1,h2]
    change Progress.atBlock 8 (u2.write 7 (.word (count (2^(d+1))))) = _
    rw [count_pow _ hd]
  let u3 := (Entry.mk 8 [] ()).before vm p m3.slots 0
  let m4 := u3.write 9 (modulus)
  have h4 : Code.invoke vm p 5 xs () = .atBlock 10 m4 := by
    rw [Code.invoke_add _ _ 4 1,h3]
    change Code.resume 9 10 ((readDivisor (divisor gold)).map (·,u3)) = _
    rw [readDivisor_eq]
    rfl
  let u4 := (Entry.mk 10 [] ()).before vm p m4.slots 0
  let m5 := u4.write 15 (Order.result)
  have h5 : Code.invoke vm p 6 xs () = .atBlock 12 m5 := by
    rw [Code.invoke_add _ _ 5 1,h4]
    change Code.resume 15 12 ((Order.split (divisor gold)).map (·,u4)) = _
    rw [Order.split_eq]
    rfl
  let u5 := (Entry.mk 12 [] ()).before vm p m5.slots 0
  let m6 := u5.write 18 (.present (.word 7))
  have h6 : Code.invoke vm p 7 xs () = .atBlock 14 m6 := by
    rw [Code.invoke_add _ _ 6 1,h5]
    change Code.resume 18 14 ((Nonresidue.pick (divisor gold)).map (·,u5)) = _
    rw [pick_gold]
    rfl
  rw [Code.invoke_add _ _ 7 2,h6]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Root

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
