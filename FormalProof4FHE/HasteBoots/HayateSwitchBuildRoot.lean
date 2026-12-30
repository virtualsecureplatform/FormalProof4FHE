module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRootStart

@[expose] public section
/-! Each successful square root feeds the next iteration. The
failure and assertion branches propagate through the Option match.
The degree must fit one u64. A zero degree fails the Rust assertion. -/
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

attribute [local irreducible] Sqrt.execute

variable (d i x : ℕ)

theorem test (hd : d+1 < 64) :
    Path vm p (row d i x 19) 1 (row d i x (if i < d then 20 else 21)) := by
  intro b
  have sub : (d+1+2^64-1)%2^64 = d := by
    rw [sub_one _ (by omega) (lt_trans hd (by decide))]
    rfl
  change Entry.has _ (Progress.atBlock
    (if decide (i < (d+1+2^64-1)%2^64) then 20 else 21)
      ((row d i x 19).before vm p b 0))
  rw [sub]
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem body (hx : x < radix) (b : Bank Unit) :
    vm.run p ((row d i x 20).start b) 1 =
      Code.resume 28 23 ((answer (sqrt gold oddPart 32 7 x)).map
        (·,(row d i x 20).before vm p b 0)) := by
  let e := row d i x 20
  let m := e.before vm p b 0
  change Code.resume 28 23 ((Sqrt.execute (divisor gold) (.word oddPart)
    (.word 32) (.word 7) (.word x)).map (·,m)) = _
  rw [Sqrt.execute_eq _ _ _ _ _ (by decide) (by decide) (by decide) hx]

theorem step (hx : x < radix) (hi : i+1 < 64) {y : ℕ}
    (h : sqrt gold oddPart 32 7 x = .root y) :
    Path vm p (row d i x 20) 3 (row d (i+1) y 19) := by
  have fit : i+1 < radix := lt_trans hi (by decide)
  rw [← Nat.mod_eq_of_lt fit]
  intro b
  rw [Machine.run_add _ 1 2,body d i x hx,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem reject (hx : x < radix) (h : sqrt gold oddPart 32 7 x = .noRoot) :
    Output vm p (row d i x 20) maybe (answer .noRoot) := by
  intro b
  refine ⟨1+3,?_⟩
  rw [Machine.run_add,body d i x hx,h]
  rfl

theorem abortRun (hx : x < radix) (h : sqrt gold oddPart 32 7 x = .assertionFailure) :
    Output vm p (row d i x 20) maybe none := by
  intro b
  refine ⟨1,?_⟩
  rw [body d i x hx,h]
  rfl

theorem done : Output vm p (row d i x 21) maybe (answer (.root x)) := fun _ => ⟨1,rfl⟩

attribute [local irreducible] row

theorem chain (k : ℕ) (hd : d+1 < 64) (hi : i+k = d) (hx : x < radix) :
    Output vm p (row d i x 19) maybe (answer (lift gold oddPart 32 7 k x)) := by
  induction k generalizing i x with
  | zero =>
    have h := test d i x hd
    rw [ite_eq_right (by omega : ¬i < d)] at h
    exact (done d i x).after h
  | succ k ih =>
    have h := test d i x hd
    rw [ite_eq_left (by omega : i < d)] at h
    rw [lift]
    cases root : sqrt gold oddPart 32 7 x with
    | noRoot => exact (reject d i x hx root).after h
    | assertionFailure => exact (abortRun d i x hx root).after h
    | root y =>
      exact (ih (i+1) y (by omega) (sqrt_lt hx root)).after
        (h.trans (step d i x hx (by omega) root))

theorem find_eq (hd : d+1 < 64) :
    find (divisor gold) (.word (2^(d+1))) = answer (construct gold d) := by
  rw [construct_eq]
  exact (chain d 0 _ d hd (Nat.zero_add _) (by decide)).start (start d hd)

theorem find_zero : find (divisor gold) (.word 0) = none :=
  project_eq (n := 3) rfl

end Root

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
