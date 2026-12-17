import FormalProof4FHE.LWE.GSWOneCircularReorderKernelSign

/-! # A finite bound from alternating signed totals in the original game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

variable {n m u d : ℕ} (f : Groups n → ℝ)

noncomputable def oriented (u j : ℕ) :=
  f ∅ * (-1:ℝ)^(reach u + 1) * Color.total f j

theorem orient (hu : 2 ≤ u) (R : Finset ℕ)
    (ha : Alternates (fun j ↦ f ∅ * (Color.total f j * kernelAt u j * share n m j)) R) :
    Alternates (oriented f u) R := by
  intro j hj
  have hp := mul_nonneg (kernel_sign hu j) (show 0 ≤ share n m j by unfold share; positivity)
  refine pos_of_mul_pos_left ?_ hp
  have he : (-1:ℝ)^(reach u+1) * (-1)^(reach u+1) = 1 := by rw [← mul_pow]; simp
  have hh := ha j hj
  refine hh.trans_eq ?_
  unfold oriented
  linear_combination -(f ∅ * Color.total f j * kernelAt u j * share n m j *
    (-1:ℝ)^(R.filter (· < j)).card) * he

def light (u m : ℕ) : Prop :=
  ∀ R ⊆ exceptional f u m, Alternates (oriented f u) R → ∑ i ∈ R, charge i ≤ 1/4

theorem oscillation_bound (b : ℝ) (hu : 3 ≤ u) (hn : u^2*(2*d) ≤ n)
    (hf : ∀ S, |f S| ≤ 1) (hb : 0 ≤ b) (hl : ∀ S : Groups n, d ≤ S.card → |f S| ≤ b)
    (hc : light f u (u^2*(2*d))) :
    |f ∅| ≤ ((n:ℝ)+1)^2 * ((u:ℝ)^8 * (b + (1/2)^d) +
      ((n+1:ℕ):ℝ) * (u:ℝ)^8 * (1/2)^reach u) := by
  let m := u^2*(2*d)
  let J := exceptional f u m
  let c := fun j ↦ Color.total f j * kernelAt u j * share n m j
  have hj : ∀ j ∈ J, 0 < j ∧ j ≤ n := by
    intro j h
    obtain ⟨hr,hj,_⟩ := exceptional_large f hn h
    exact ⟨(Nat.zero_le _).trans_lt hr,hj.trans hn⟩
  refine alternating_bound J hj _ c _ (by positivity) ?_
    (fun R hr ha ↦ hc R hr (orient f (by omega) R ha))
  intro x hx
  exact (abs_sub_le _ (pooled u m (scaleTable f x)) _).trans
    (add_le_add (scaled_pool f b hu hn hf hb hl x hx)
      (scale_prune f (by omega) hn x ⟨by linarith [hx.1],hx.2⟩))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
