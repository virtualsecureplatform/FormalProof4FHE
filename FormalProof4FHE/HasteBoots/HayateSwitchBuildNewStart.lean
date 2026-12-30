module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildPrime
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewVM

@[expose] public section
/-! Execution through the minimum-size check, power-of-two test,
primality gate and FnMut call. The captured root and Boolean flag
are read from distinct locals. -/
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

namespace NewPlan
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTDiv64Initialization (mulMod)
open ConcreteNTTGoldPlan (Plan assemble)

attribute [local irreducible] build Gate.check Capture.invoke

def args (n : ℕ) : List V := [.word n,modulus]
def first (n : ℕ) :=
  (Code.before vm p 0 (args n) ()).write 3 (divisor gold)
def afterSize (n : ℕ) : Mem :=
  (Entry.mk 2 [] ()).before vm p (first n).slots 0

theorem size (n : ℕ) : Code.invoke vm p 2 (args n) () =
    .atBlock (if n < 16 then 3 else 4) (afterSize n) := by
  let m := Code.before vm p 0 (args n) ()
  have h : Code.invoke vm p 1 (args n) () = Code.resume 3 2 ((build modulus).map (·,m)) := rfl
  rw [Code.invoke_add _ _ 1 1,h,initialized]
  change Progress.atBlock (if decide (n < 16) then 3 else 4) (afterSize n) = _
  simp only [decide_eq_true_eq]

theorem small (n : ℕ) (h : n < 16) : raw n = some .absent := by
  apply project_eq (n := 4)
  change project observed (Code.invoke vm p 4 (args n) ()) = _
  rw [Code.invoke_add _ _ 2 2,size,ite_eq_left h]
  rfl

def captured (n : ℕ) (test w : V) : Frame :=
  ⟨15,[(1,.word n),(2,modulus),(3,divisor gold),(5,w),(16,test)],()⟩

def recorded (n : ℕ) (o : Progress Unit Unit) : Option (V × V) → Prop
  | some (test,w) => (captured n test w).has o
  | none => o = .stopped

theorem probe (d : ℕ) (lo : 16 ≤ 2^d) :
    recorded (2^d) (Code.invoke vm p 7 (args (2^d)) ())
      (Capture.invoke (divisor gold) (.word (2^d)) .absent) := by
  let n := 2^d
  let m2 := afterSize n
  let u2 := (Entry.mk 4 [] ()).before vm p m2.slots 0
  let m3 := u2.write 12 (.flag true)
  have h3 : Code.invoke vm p 3 (args n) () = .atBlock 7 m3 := by
    rw [Code.invoke_add _ _ 2 1,size,ite_eq_right (not_lt.mpr lo)]
    change Progress.atBlock 7 (u2.write 12 (.flag (Root.powerTest (2^d)))) = _
    rw [Root.test_pow]
  let u3 := (Entry.mk 7 [] ()).before vm p m3.slots 1
  let m5 := u3.write 14 (.flag true)
  have h5 : Code.invoke vm p 5 (args n) () = .atBlock 11 m5 := by
    rw [Code.invoke_add _ _ 3 2,h3]
    change Code.resume 14 11 ((Gate.check modulus).map (·,u3)) = _
    rw [Gate.check_eq]
    rfl
  let u5 := (Entry.mk 11 [] ()).before vm p m5.slots 1
  have h7 : Code.invoke vm p 7 (args n) () =
      Code.resume 16 15 ((Capture.invoke (divisor gold) (.word n) .absent).map
        (fun z => (z.1,u5.write 5 z.2))) := by
    rw [Code.invoke_add _ _ 5 2,h5]
    rfl
  rw [h7]
  change recorded n _ (Capture.invoke (divisor gold) (.word n) .absent)
  cases Capture.invoke (divisor gold) (.word n) .absent with
  | none => rfl
  | some z => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
