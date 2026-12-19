module
public import FormalProof4FHE.TFHE.PBSBackwardNumbers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Collapse
open Triple.Dormant
/- A finite model for testing one-step proof techniques. None of the
maps below is asserted to be a TFHE transition. -/
variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]

omit [Nonempty X] in
theorem relabel (f : Equiv.Perm X → ℝ) (x y : X) :
    (𝔼 s, f s) = 𝔼 s, f ((Equiv.swap x y).trans s) := by
  let e : Equiv.Perm (Equiv.Perm X) :=
    ⟨fun s => (Equiv.swap x y).trans s,fun s => (Equiv.swap x y).trans s,
      fun s => by ext z; simp,fun s => by ext z; simp⟩
  exact (Fintype.expect_equiv e _ f (fun _ => rfl)).symm

theorem image (x : X) (f : X → ℝ) :
    (𝔼 s : Equiv.Perm X, f (s x)) = 𝔼 z, f z := by
  have h (y : X) : (𝔼 s : Equiv.Perm X, f (s x)) = 𝔼 s : Equiv.Perm X, f (s y) := by
    simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using
      relabel (fun s => f (s x)) x y
  calc
    _ = 𝔼 y, 𝔼 s : Equiv.Perm X, f (s y) := by simp only [←h,Fintype.expect_const]
    _ = 𝔼 z, f z := by
      rw [Finset.expect_comm]
      have he (s : Equiv.Perm X) : (𝔼 z, f (s z)) = 𝔼 z, f z :=
        Fintype.expect_equiv s _ _ fun _ => rfl
      simp only [he,Fintype.expect_const]

omit [Nonempty X] in
theorem off (x y z : X) (hy : x ≠ y) (hz : x ≠ z) (f : X → X → ℝ) :
    (𝔼 s : Equiv.Perm X, f (s x) (s y)) = 𝔼 s : Equiv.Perm X, f (s x) (s z) := by
  simpa only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hy hz]
    using relabel (fun s => f (s x) (s y)) y z

theorem total (x : X) (f : X → X → ℝ) :
    (∑ y, 𝔼 s : Equiv.Perm X, f (s x) (s y)) = 𝔼 z, ∑ u, f z u := by
  rw [←Finset.expect_sum_comm,←image x (fun z => ∑ u, f z u)]
  refine Finset.expect_congr rfl fun s _ => ?_
  exact Fintype.sum_equiv s _ _ (fun _ => rfl)
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
