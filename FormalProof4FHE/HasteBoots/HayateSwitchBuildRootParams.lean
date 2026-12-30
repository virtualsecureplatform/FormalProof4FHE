module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildSquare
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildNonresidue
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeRoot

@[expose] public section
/-! Pin both integer parameters and the exact first nonresidue.
Use the initialized-to-word theorem before evaluating the fixed instances. -/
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

open ConcreteNTTInitializedRootConstruction (nonresidue lift construct)
open ConcreteNTTInitializedSquareRoot (sqrt)
open ConcreteNTTRootConstruction (factorTwos)

def count (x : ℕ) := (BitVec.ofNat 64 x).ctz.toNat

theorem count_pow (k : ℕ) (hk : k < 64) : count (2^k) = k := by
  have fit : 2^k < 2^64 := Nat.pow_lt_pow_right (by decide) hk
  have ne : BitVec.ofNat 64 (2^k) ≠ 0 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at h
    change 2^k = 0 at h
    exact (Nat.ne_of_gt (by positivity)) h
  have h := BitVec.getLsbD_true_ctz_of_ne_zero ne
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.symm

theorem factor :
    factorTwos (gold.divisor.val-1) = (oddPart,32) := by
  change factorTwos (goldilocksModulus-1) = _
  decide +kernel

theorem first :
    nonresidue gold (Nonresidue.exponent gold) (gold.divisor.val-2) 2 = some 7 := by
  rw [ConcreteNTTInitializedRootConstruction.nonresidue_eq gold correct _ _ _
    (by decide) (by decide)]
  change ConcreteNTTWordRootConstruction.nonresidue goldilocksModulus
    ((goldilocksModulus-1)/2) (goldilocksModulus-2) 2 = some 7
  decide +kernel

theorem pick_gold : Nonresidue.pick (divisor gold) = some (.present (.word 7)) := by
  rw [Nonresidue.pick_eq _ (by decide),first]
  rfl

theorem construct_eq (d : ℕ) :
    construct gold d = lift gold oddPart 32 7 d (goldilocksModulus-1) := by
  rw [construct]
  rw [factor,← show Nonresidue.exponent gold = (gold.divisor.val-1)/2 from rfl,first]
  rfl

theorem sqrt_lt {x y : ℕ} (hx : x < radix)
    (h : sqrt gold oddPart 32 7 x = .root y) : y < radix := by
  rw [ConcreteNTTInitializedSquareRoot.sqrt_eq gold correct _ _ _ _ (by decide)
    (by decide) (by decide) hx] at h
  exact (ConcreteNTTWordSquareRoot.sqrt_root_lt _ _ _ _ _ _ (by decide) (by decide)
    (by decide) hx h).trans gold.divisor.isLt

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
