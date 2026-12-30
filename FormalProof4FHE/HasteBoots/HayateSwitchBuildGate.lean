module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRound
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildDivider
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeGate

@[expose] public section
/-! The actual Goldilocks modulus survives the twelve small
trial divisions. The loop divides out precisely 32 factors of two. -/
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

open ConcreteNTTPlanRootPowers (goldilocksDivisor)
open ConcreteNTTDiv64Initialization (buildState Correct initialize_correct)

def gold : State := buildState goldilocksDivisor (by decide)
def modulus : V := .word goldilocksModulus

theorem correct : Correct gold := initialize_correct _ _

theorem initialized : build modulus = some (divisor gold) :=
  build_eq goldilocksDivisor (by decide)

def oddPart : ℕ := 2^32-1

theorem pass {a : ℕ} (lo : 2 ≤ a) (hi : a ≤ 37) :
    Round.check (divisor gold) (.word 32) (.word oddPart) (.word a) = some (.flag true) := by
  have bound : a < goldilocksModulus := lt_of_le_of_lt hi (by decide)
  have fit : a < radix := bound.trans goldilocksDivisor.isLt
  have nz : (a : ZMod gold.divisor.val) ≠ 0 := by
    intro eq
    have h := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (show a < gold.divisor.val from bound),ZMod.val_zero] at h
    omega
  let _ : Fact (Nat.Prime gold.divisor.val) :=
    inferInstanceAs (Fact (Nat.Prime goldilocksModulus))
  rw [Round.check_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide) fit,
    ConcreteNTTMillerRabinRound.round_passes gold correct _ _ _ (by decide) fit nz (by decide)]

namespace Gate

def ops : Action
  | 902,[x] => build x
  | 932,[d,s,q,a] => Round.check d s q a
  | _,_ => none

def vm := Code.plain ops
def p := Code.isPrime
def check (x : V) := run vm p [x]

def row (pc k q : ℕ) : Frame := ⟨pc,[(1,modulus),(64,.word k),(65,.word q)],()⟩
def ready (pc : ℕ) : Frame :=
  ⟨pc,[(72,.word 32),(73,.word oddPart),(77,divisor gold)],()⟩

theorem trials : (row 52 0 (oddPart*2^32)).has (Code.invoke vm p 26 [modulus] ()) :=
  ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem half (k q : ℕ) (hk : k < 32) :
    Path vm p (row 52 k (q*2)) 4 (row 52 (k+1) q) := by
  let e := row 52 k (q*2)
  have t : Path vm p (row 55 k (q*2)) 2 (row 52 ((k+1)%radix) (q*2/2)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have f : k+1 < radix := lt_of_le_of_lt (Nat.succ_le_iff.mpr hk) (by decide)
  rw [Nat.mod_eq_of_lt f,Nat.mul_div_cancel _ (by decide)] at t
  have first : Path vm p e 2 (row 55 k (q*2)) := by
    intro c
    have h' : vm.run p (e.start c) 2 =
        Progress.atBlock (if decide ((q*2)%2 = 0) then 55 else 56) (e.before vm p c 1) := rfl
    rw [Nat.mul_mod_left _ _,decide_eq_true rfl,ite_eq_left rfl] at h'
    rw [h']
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact first.trans t

attribute [local irreducible] build Round.check

theorem last : Path vm p (row 52 32 oddPart) 3 (ready 60) := by
  intro b
  let e := row 52 32 oddPart
  let m := e.before vm p b 2
  change Entry.has _ (Code.resume 77 60 ((build modulus).map (·,m)))
  rw [initialized]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] row ready

theorem factor (i k : ℕ) (h : i+k = 32) :
    Path vm p (row 52 i (oddPart*2^k)) (4*k+3) (ready 60) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one,show i = 32 by omega]
    exact last
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc,show 4*(k+1)+3 = 4+(4*k+3) by omega]
    exact (half i _ (by omega)).trans (ih _ (by omega))

end Gate

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
