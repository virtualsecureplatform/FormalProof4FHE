module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewStart

@[expose] public section
/-! At log size 63 the doubled degree wraps to zero. Trace the
assertion separately from the rejection and successful root paths. -/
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

theorem overflow : attempt (2^63) = none := by
  have seen := probe 63 (by decide)
  rw [Capture.overflow] at seen
  have fail : run vm p (args (2^63)) = none := stopped (n := 7) seen
  change ((run vm p (args (2^63))).map observed).bind Read.decode = _
  rw [fail]
  rfl

def opened (n : ℕ) (w : Limb) : Frame :=
  ⟨22,[(1,.word n),(2,modulus),(3,divisor gold),(20,.word 64),(22,limb w)],()⟩

theorem unwrap (n : ℕ) (x : ℕ) (hx : x < radix) :
    Path vm p (captured n (.flag false) (.present (.word x))) 4 (opened n (word x)) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact (word_eq x hx).symm

theorem miss (n : ℕ) : Output vm p (captured n (.flag true) .absent) observed (some .absent) :=
  fun _ => ⟨3,rfl⟩

variable (d : ℕ) (lo : 16 ≤ 2^d) (hi : d+1 < 64)
include lo hi

theorem enter {x : ℕ} (root : construct gold d = .root x) (hx : x < radix) :
    (opened (2^d) (word x)).has (Code.invoke vm p 11 (args (2^d)) ()) := by
  have seen := probe d lo
  rw [Capture.test d hi,root] at seen
  change (captured (2^d) (.flag false) (.present (.word x))).has
    (Code.invoke vm p 7 (args (2^d)) ()) at seen
  obtain ⟨b,hb⟩ := Entry.restart seen
  rw [Code.invoke_add _ _ 7 4,hb]
  exact unwrap _ _ hx b

theorem rejected (root : construct gold d = .noRoot) : raw (2^d) = some .absent := by
  have seen := probe d lo
  rw [Capture.test d hi,root] at seen
  exact (miss (2^d)).start (xs := args (2^d)) (n := 7) seen

theorem assertion (root : construct gold d = .assertionFailure) : raw (2^d) = none := by
  have seen := probe d lo
  rw [Capture.test d hi,root] at seen
  have fail : run vm p (args (2^d)) = none := stopped (n := 7) seen
  change (run vm p (args (2^d))).map observed = _
  rw [fail,Option.map_none]

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
