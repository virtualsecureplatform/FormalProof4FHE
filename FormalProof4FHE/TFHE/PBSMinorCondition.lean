module
public import FormalProof4FHE.TFHE.PBSMinorResponse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

variable {A B : Type} [Fintype B] [Nonempty B]
def fixed (x y : Cipher) (f : SwitchMasks → A) :=
  ∀ W d u, coeff x d = 0 → coeff y d = 0 → f (W + move d u) = f W

/-- Average over a change of the *one* switch table selected from its
previous responses. The change must leave exactly those observations fixed. -/
theorem condition {x y : Cipher} {f : SwitchMasks → A} (hf : fixed x y f)
    (P : A → Prop) (G : A → SwitchMasks → Prop) (u : B → Vector) (t : ℝ)
    (h : ∀ a, P a → ∃ d, coeff x d = 0 ∧ coeff y d = 0 ∧
      ∀ W, (𝔼 b, flag (G a (W + move d (u b)))) ≤ t) :
    (𝔼 W, flag (P (f W) ∧ G (f W) W)) ≤ t * 𝔼 W, flag (P (f W)) := by
  have hh (a : A) : ∃ d, coeff x d = 0 ∧ coeff y d = 0 ∧
      (P a → ∀ W, (𝔼 b, flag (G a (W + move d (u b)))) ≤ t) := by
    by_cases ha : P a
    · obtain ⟨d,hx,hy,hs⟩ := h a ha
      exact ⟨d,hx,hy,fun _ => hs⟩
    exact ⟨0,zero _,zero _,fun p => (ha p).elim⟩
  choose d hd using hh
  let g := fun b W => W + move (d (f W)) (u b)
  have he (b W) : f (g b W) = f W := hf W _ _ (hd _).1 (hd _).2.1
  let e : B → Equiv.Perm SwitchMasks := fun b => Equiv.ofBijective (g b)
    (Finite.injective_iff_bijective.mp (by
      intro W V hv
      have ha := (he b W).symm.trans ((congrArg f hv).trans (he b V))
      unfold g at hv
      rw [ha] at hv
      exact add_right_cancel hv))
  have ht (b : B) :
      (𝔼 W, flag (P (f (g b W)) ∧ G (f (g b W)) (g b W))) =
        𝔼 W, flag (P (f W) ∧ G (f W) W) :=
    Fintype.expect_equiv (e b) _ _ (fun _ => rfl)
  have hmean := Finset.expect_congr (s := Finset.univ) rfl (fun b _ => ht b)
  rw [Fintype.expect_const] at hmean
  rw [←hmean]
  simp only [he]
  rw [Finset.expect_comm,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro W _
  by_cases hp : P (f W)
  · simp only [hp,true_and,flag_true trivial,mul_one]
    exact (hd _).2.2 hp W
  simp only [hp,false_and,flag_false not_false,Fintype.expect_const,mul_zero,le_refl]
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
