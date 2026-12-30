module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNewReturn

@[expose] public section
/-! Compose the constructor paths without a table assumption.
The bound on the degree justifies allocation lengths and both shifts. -/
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

open ConcreteNTTPlanRootPowers (goldilocksDivisor)
open ConcreteNTTDiv64Initialization (new)
open ConcreteNTTInitializedRootConstruction (newRoot)

theorem initialized_gold : new goldilocksDivisor = .initialized gold := by
  rw [new,dite_eq_left (by decide)]
  rfl

theorem root_bound (d x : ℕ) (h : construct gold d = .root x) :
    x < gold.divisor.val := by
  apply ConcreteNTTInitializedRootConstruction.newRoot_lt goldilocksDivisor d x (by decide)
  rw [newRoot,initialized_gold]
  exact h

theorem assembled (d x : ℕ) (lo : 16 ≤ 2^d) (hi : d+1 < 64)
    (root : construct gold d = .root x)
    (ps : Array Limb) (powers : ConcreteNTTRootPowerArray.build gold (2*2^d) (word x) = some ps)
    (tw : Array Limb × Array Limb)
    (built : ConcreteNTTTwiddleArray.build gold (word x) d = some tw) :
    raw (2^d) = some (Arrays.packed ⟨d,word x,ps,tw⟩) := by
  let a : Arrays := ⟨d,word x,ps,tw⟩
  have hx := (root_bound d x root).trans gold.divisor.isLt
  have pos : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    exact absurd lo (by decide))
  have fit : 2*2^d < radix := by
    rw [Nat.mul_comm,← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) hi
  have f := a.params.powers (show 2 ≤ 2*2^d by omega) fit ps powers
  have g := a.attach x pos hi root hx built
  exact ((a.result pos (Nat.lt_of_succ_lt hi)).after (f.trans g)).start (enter d lo hi root hx)

theorem successful (d x : ℕ) (lo : 16 ≤ 2^d) (hi : d+1 < 64)
    (root : construct gold d = .root x) :
    ∃ plan, ConcreteNTTGoldPlan.goldilocks d = .constructed plan ∧
      attempt (2^d) = some (some plan) := by
  have bound := root_bound d x root
  have canonical : (word x).val < gold.divisor.val := by
    rw [ConcreteNTTInitializedSearch.word_value _ (bound.trans gold.divisor.isLt)]
    exact bound
  obtain ⟨ps,powers,_⟩ := ConcreteNTTRootPowerArray.build_correct gold correct (2*2^d) (word x)
    (by omega) canonical
  obtain ⟨tw,built,_⟩ := ConcreteNTTTwiddleArray.build_correct gold correct (word x) d
    (Nat.le_of_succ_le hi.le)
  let a : Arrays := ⟨d,word x,ps,tw⟩
  refine ⟨assemble d a.stage,?_,?_⟩
  · simp only [ConcreteNTTGoldPlan.goldilocks,ite_eq_left hi,
      ConcreteNTTConstructedTwiddles.goldilocks,
      ConcreteNTTPlanRootPowers.goldilocks,initialized_gold,ite_eq_right (not_lt.mpr lo),
      ConcreteNTTPlanRootPowers.goldilocks_prime_gate,ConcreteNTTPlanRootPowers.finish,
      root,powers,ConcreteNTTConstructedTwiddles.build,built]
    rfl
  rw [attempt,assembled d x lo hi root _ powers _ built,Option.bind_some]
  exact Read.decode_eq _

end NewPlan

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
