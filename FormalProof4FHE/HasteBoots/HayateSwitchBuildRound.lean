module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRoundStep

@[expose] public section
/-! The two direct successes and the repeated-squaring path
of is_prime_miller_rabin_iter implement the same word predicate. -/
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

attribute [local irreducible] exp times readDivisor

namespace Round
open ConcreteNTTInitializedSearch (power power_lt)
open ConcreteNTTMillerRabinRound (round squares)
variable (d : State) (s q a x : ℕ)

def args : List V := [divisor d,.word s,.word q,.word a]
def start : Frame :=
  ⟨4,[(1,divisor d),(2,.word s),(5,.word x),(10,limb d.divisor)],()⟩

def compare (pc t : ℕ) : Frame :=
  ⟨pc,[(1,divisor d),(2,.word s),(5,.word x),(9,.word t)],()⟩

theorem entry (hq : q < radix) (ha : a < radix) :
    (start d s (power d a q)).has (Code.invoke vm p 2 (args d s q a) ()) := by
  let xs := args d s q a
  let m0 := Code.args xs ()
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 5 (.word (power d a q))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 5 2 ((exp (divisor d) (.word a) (.word q)).map (·,u0)) = _
    rw [exp_nat d ha hq]
    rfl
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 10 (limb d.divisor)
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 10 4 ((readDivisor (divisor d)).map (·,u1)) = _
    rw [readDivisor_eq]
    rfl
  rw [h2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem unit (pos : 0 < d.divisor.val) : Path vm p (start d s x) 1
    (compare d s x (if x = 1 then 5 else 6) (d.divisor.val-1)) := by
  rw [← sub_one d.divisor.val pos d.divisor.isLt]
  intro b
  change Entry.has _ (Progress.atBlock (if decide (x = 1) then 5 else 6)
    ((start d s x).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem negative (t : ℕ) :
    Path vm p (compare d s x 6 t) 1 (compare d s x (if x = t then 8 else 9) t) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (x = t) then 8 else 9)
    ((compare d s x 6 t).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem iterate :
    Path vm p (compare d s x 9 (d.divisor.val-1)) 1 (row d s 0 x 11) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem one (t : ℕ) : Returns vm p (compare d s x 5 t) (.flag true) := fun _ => ⟨3,rfl⟩
theorem neg (t : ℕ) : Returns vm p (compare d s x 8 t) (.flag true) := fun _ => ⟨3,rfl⟩

attribute [local irreducible] compare start row

theorem result (hd : 0 < d.divisor.val) (pos : 0 < s) (fit : s < radix)
    (hx : x < radix) : Returns vm p (start d s x)
    (.flag (if x = 1 ∨ x = d.divisor.val-1 then true else squares d (s-1) x)) := by
  have path := unit d s x hd
  by_cases h : x = 1
  · rw [ite_eq_left h] at path
    rw [ite_eq_left (Or.inl h)]
    exact (one d s x _).after path
  rw [ite_eq_right h] at path
  have test := path.trans (negative d s x _)
  by_cases eq : x = d.divisor.val-1
  · rw [ite_eq_left eq] at test
    rw [ite_eq_left (Or.inr eq)]
    exact (neg d s x _).after test
  rw [ite_eq_right eq] at test
  rw [ite_eq_right (not_or.mpr ⟨h,eq⟩)]
  exact (chain d s 0 x pos fit _ (by omega) hx).after (test.trans (iterate d s x))

def check (d s q a : V) := run vm p [d,s,q,a]

theorem check_eq (hd : 0 < d.divisor.val) (pos : 0 < s) (fit : s < radix)
    (hq : q < radix) (ha : a < radix) :
    check (divisor d) (.word s) (.word q) (.word a) = some (.flag (round d s q a)) :=
  (result d s _ hd pos fit (power_lt d a q)).start (entry d s q a hq ha)

end Round

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
