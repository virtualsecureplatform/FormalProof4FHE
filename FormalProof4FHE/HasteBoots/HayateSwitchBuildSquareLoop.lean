module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildSquareAdvance

@[expose] public section
/-! All square-root exits. The ordinary no-root branch and the
assertion failure have different finite traces. -/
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

namespace Sqrt
open ConcreteNTTInitializedSearch (search search_le multiply_lt power power_lt)
open ConcreteNTTInitializedSquareRoot (loop sqrt)

namespace Stage
variable (s : Stage)

theorem zero :
    Path vm p (s.row 9) 1 (s.row (if s.t = 0 then 10 else 11)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (s.t = 0) then 10 else 11)
    ((s.row 9).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem one :
    Path vm p (s.row 11) 1 (s.row (if s.t = 1 then 12 else 13)) := by
  intro b
  change Entry.has _ (Progress.atBlock (if decide (s.t = 1) then 12 else 13)
    ((s.row 11).before vm p b 0))
  simp only [decide_eq_true_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem enter : Path vm p (s.row 13) 1 (s.seek 0 s.t 14) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
theorem trivialRoot : Output vm p (s.row 10) maybe (answer (.root 0)) := fun _ => ⟨1,rfl⟩
theorem found : Output vm p (s.row 12) maybe (answer (.root s.r)) := fun _ => ⟨1,rfl⟩

theorem exhausted (i u : ℕ) : Output vm p (s.finish i u 22) maybe
    (answer (if u = 1 then .noRoot else .assertionFailure)) := by
  intro b
  let e := s.finish i u 22
  have h : vm.run p (e.start b) 1 =
      Progress.atBlock (if decide (u = 1) then 24 else 25) (e.before vm p b 0) := rfl
  refine ⟨1+1,?_⟩
  rw [Machine.run_add,h]
  simp only [decide_eq_true_eq]
  split <;> rfl

attribute [local irreducible] seek finish row

theorem run_loop (s : Stage) (ok : s.Valid) :
    Output vm p (s.row 9) maybe (answer (loop s.d s.m s.c s.t s.r)) := by
  rw [loop]
  have h := s.zero
  by_cases hz : s.t = 0
  · rw [ite_eq_left hz] at h ⊢
    exact s.trivialRoot.after h
  rw [ite_eq_right hz] at h ⊢
  have g := h.trans s.one
  by_cases hu : s.t = 1
  · rw [ite_eq_left hu] at g ⊢
    exact s.found.after g
  rw [ite_eq_right hu] at g ⊢
  have small := lt_of_le_of_lt ok.width (by decide : 64 < radix)
  obtain ⟨n,path⟩ := s.scan 0 s.t s.m small (Nat.zero_add _) ok.t
  rw [Nat.zero_add] at path
  have reach := (((g.trans s.enter).trans path).trans (s.branch _ _))
  by_cases same : (search s.d s.m s.t).1 = s.m
  · rw [ite_eq_left same] at reach ⊢
    exact (s.exhausted _ _).after reach
  rw [ite_eq_right same] at reach ⊢
  have lt := lt_of_le_of_ne (search_le s.d s.m s.t) same
  exact (run_loop (s.advance _) (s.valid _ ok lt)).after (reach.trans (s.update _ _ ok lt))
termination_by s.m
decreasing_by exact lt

end Stage

end Sqrt

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
