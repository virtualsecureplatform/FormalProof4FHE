module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewPowers

@[expose] public section
/-! Pass the actual empty tables to the extracted initializer.
After the return the two updated slots feed the final Plan aggregate. -/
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

structure Arrays where
  d : ℕ
  w : Limb
  powers : Array Limb
  tw : Array Limb × Array Limb

namespace Arrays
variable (a : Arrays)

def params := Params.mk (2^a.d) a.w

def row (pc : ℕ) (extra : Live Unit := []) : Frame :=
  ⟨pc,extra ++ a.params.buffers (array a.powers) (array a.tw.1) (array a.tw.2),()⟩

def stage : ConcreteNTTConstructedTwiddles.Stage :=
  ⟨⟨gold,a.w,a.powers⟩,a.tw.1,a.tw.2⟩

attribute [local irreducible] Twiddle.generate

theorem attach (x : ℕ) (lo : 0 < a.d) (hi : a.d+1 < 64)
    (root : construct gold a.d = .root x) (hx : x < radix)
    (built : ConcreteNTTTwiddleArray.build gold (word x) a.d = some a.tw) :
    Path vm p (a.params.row 89 (array a.powers)) 4 (a.row 100) := by
  intro b
  let e := a.params.row 89 (array a.powers)
  let m := e.before vm p b 2
  have t : vm.run p (e.start b) 3 =
      Code.resume 190 98
        ((Twiddle.generate modulus (2^a.d) (zeroes (2^a.d)) (zeroes (2^a.d))).map fun v =>
          (.absent,(m.write 28 (v.field 0)).write 31 (v.field 1))) := rfl
  rw [Machine.run_add _ 3 1,t,Twiddle.generate_eq _ _ lo hi root hx _ built]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Arrays

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
