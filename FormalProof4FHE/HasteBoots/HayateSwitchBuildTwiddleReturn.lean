module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddleFill

@[expose] public section
/-! Read both arrays at the actual return, using the finite
iteration count from the extracted body. The first iteration takes the
shorter branch and every subsequent iteration negates its inverse word. -/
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

def generate (q : V) (n : ℕ) (a b : V) : Option V :=
  (Code.mutate vm p (5+Context.fuel n 0) (args q (.word n)) (.pair a b) ()).map
    (fun z => z.2.1)

theorem generate_eq (d x : ℕ) (lo : 0 < d) (hi : d+1 < 64)
    (root : construct gold d = .root x) (hx : x < radix)
    (out : Array Limb × Array Limb)
    (built : ConcreteNTTTwiddleArray.build gold (word x) d = some out) :
    generate modulus (2^d) (zeroes (2^d)) (zeroes (2^d)) =
      some (both out.1 out.2) := by
  let c : Context := ⟨d,word x⟩
  let a : Array Limb := Array.replicate (2^d) 0
  have path := c.fill 0 1 (2^d) a a out ⟨lo,hi⟩ (Nat.zero_add _) (by decide) built
  have start := enter d x hi root hx (both a a)
  rw [generate,← array_zero,Code.mutate,Code.invoke_add]
  obtain ⟨b,hb⟩ := Entry.restart start
  change Option.map _ (Code.observe vm p (vm.run p
    (Code.invoke vm p 5 (Code.external p (args modulus (.word (2^d))) (both a a)) ())
    (Context.fuel (2^d) 0))) = _
  rw [hb]
  obtain ⟨last,h⟩ := Entry.restart (path b)
  rw [h]
  rfl

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
