module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewSuccess

@[expose] public section
/-! Account for all normal and exceptional constructor results at every
representable power-of-two size. The outer option distinguishes a stopped
execution from a normal return of the Rust option. -/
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

def result : ConcreteNTTGoldPlan.Outcome → Option (Option Plan)
  | .constructed p => some (some p)
  | .rejected => some none
  | _ => none

theorem attempt_eq (d : ℕ) (hd : d < 64) :
    attempt (2^d) = result (ConcreteNTTGoldPlan.goldilocks d) := by
  by_cases hi : d+1 < 64
  · by_cases lo : 16 ≤ 2^d
    · cases root : construct gold d with
      | root x =>
        obtain ⟨p,hp,e⟩ := successful d x lo hi root
        rw [hp]
        exact e
      | noRoot =>
        rw [attempt,rejected d lo hi root]
        simp only [ConcreteNTTGoldPlan.goldilocks,ite_eq_left hi,
          ConcreteNTTConstructedTwiddles.goldilocks,
          ConcreteNTTPlanRootPowers.goldilocks,initialized_gold,ite_eq_right (not_lt.mpr lo),
          ConcreteNTTPlanRootPowers.goldilocks_prime_gate,ConcreteNTTPlanRootPowers.finish,root]
        rfl
      | assertionFailure =>
        rw [attempt,assertion d lo hi root]
        simp only [ConcreteNTTGoldPlan.goldilocks,ite_eq_left hi,
          ConcreteNTTConstructedTwiddles.goldilocks,
          ConcreteNTTPlanRootPowers.goldilocks,initialized_gold,ite_eq_right (not_lt.mpr lo),
          ConcreteNTTPlanRootPowers.goldilocks_prime_gate,ConcreteNTTPlanRootPowers.finish,root]
        rfl
    · have h := Nat.lt_of_not_ge lo
      rw [attempt,small _ h]
      simp only [ConcreteNTTGoldPlan.goldilocks,ite_eq_left hi,
        ConcreteNTTConstructedTwiddles.goldilocks,ConcreteNTTPlanRootPowers.goldilocks,
        ite_eq_left h]
      rfl
  · rw [show d = 63 by omega,ConcreteNTTGoldPlan.doubled_size_overflow]
    exact overflow

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
