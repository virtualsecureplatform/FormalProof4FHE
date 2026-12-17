import FormalProof4FHE.LWE.GSWOneCircularSwitchMixedGridFamily
import FormalProof4FHE.LWE.GSWOneCircularExtra

/-! # Repeated interpolation for sparse sets of retained columns -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
open Interaction

noncomputable def multiplier (u t : ℕ) (p : ℝ) :=
  Extra.sweep (2*u) t (fun j ↦ (1-p)^j)

theorem damp {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {u t : ℕ} (hu : 0 < u) (ht : 0 < t)
    (hs : 54 * u * p ≤ 1) :
    |multiplier u t p| ≤ 4^t * (1/2:ℝ)^(2*(t*u)) := by
  let P := poly p (2*(t*u))
  have hn : P.natDegree < t*(2*u+1) :=
    (degree p (by positivity : 0 < 2*(t*u))).trans_le (by nlinarith)
  have he := Extra.amplitude (2*u) t (fun j ↦ (1-p)^j - P.eval (j:ℝ))
    ((1/2:ℝ)^(2*(t*u))) (by positivity) (by
      intro j hj
      rw [show P = poly p (2*(t*u)) from rfl,evaluate]
      refine (error hp _ _).trans ?_
      have hh : j ≤ (9*u)*(2*(t*u)) := by
        refine hj.trans ?_
        unfold Extra.reach
        have hx : t ≤ t*u^2 := Nat.le_mul_of_pos_right _ (by positivity)
        nlinarith
      have hc := Internal.Shuffle.scaled_choose j (t*u) (9*u) (by positivity)
        (by exact_mod_cast hh)
      refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp.1 _)).trans ?_
      rw [← mul_pow]
      apply pow_le_pow_left₀ (mul_nonneg (by positivity) hp.1)
      linarith)
  rw [Extra.sub,Extra.polynomial _ _ _ hn,sub_zero] at he
  exact he

variable {n m d : ℕ} (U : Groups n → Groups m) (F : Groups m → ℝ)

noncomputable def total (d u t : ℕ) :=
  ∑ C, Interaction.coeff F C * multiplier u t (rate U d C)

theorem close {b : ℝ} (hb : 0 ≤ b) (hd : d ≤ n)
    (hf : ∀ S ∈ Interaction.layer n d, ∀ R : Groups m, Disjoint R (U S) → |F R| ≤ b)
    (u t : ℕ) : |F Finset.univ - total U F d u t| ≤ 4^t * b := by
  let G := fun j ↦ avoided U F d j Finset.univ
  have he : G 0 = F Finset.univ := by
    simp only [G,avoided,pow_zero,mul_one,← Interaction.expand]
  have hw : Extra.sweep (2*u) t G = total U F d u t := by
    have hg : G = fun j ↦ ∑ C, Interaction.coeff F C * (1-rate U d C)^j := by
      funext j
      simp [G,avoided,monomialAt]
    rw [hg,Extra.weighted _ _ _ (Interaction.coeff F) (fun C j ↦ (1-rate U d C)^j)]
    rfl
  have ha := Extra.amplitude (2*u) t (fun j ↦ G j - if j = 0 then G 0 else 0) b hb (by
    intro j _
    by_cases hj : j = 0
    · simpa [hj] using hb
    simp only [hj,↓reduceIte,sub_zero]
    exact after U F hd hf j _ (.inl (Nat.pos_of_ne_zero hj)))
  rw [Extra.sub,Extra.origin,hw,he,abs_sub_comm] at ha
  exact ha

noncomputable def above (d u t h : ℕ) :=
  ∑ C ∈ (Internal.Shuffle.small m h)ᶜ, Interaction.coeff F C * multiplier u t (rate U d C)

theorem remove {u t h : ℕ} (hu : 0 < u) (ht : 0 < t) (hf : ∀ C, |F C| ≤ 1)
    (hh : ((m+1)*2)^h ≤ 2^(t*u))
    (hs : ∀ C : Groups m, C.card ≤ h → 54 * u * rate U d C ≤ 1) :
    |total U F d u t - above U F d u t h| ≤ 4^t * (1/2:ℝ)^(t*u) := by
  unfold total above
  rw [← Finset.sum_add_sum_compl (Internal.Shuffle.small m h),add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let B := (4:ℝ)^t * (1/2:ℝ)^(2*(t*u))
  refine (Finset.sum_le_sum (g := fun C ↦ |Interaction.coeff F C| * B)
    (fun C hc ↦ ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (damp (interval _ _ _) hu ht (hs C (Finset.mem_filter.mp hc).2)) (abs_nonneg _)
  rw [← Finset.sum_mul]
  have hm : ∑ C ∈ Internal.Shuffle.small m h, |Interaction.coeff F C| ≤ (2:ℝ)^(t*u) :=
    (Internal.Shuffle.small_mass _ hf h).trans (by exact_mod_cast hh)
  refine (mul_le_mul_of_nonneg_right hm (by unfold B; positivity)).trans_eq ?_
  unfold B
  rw [two_mul (t*u),pow_add]
  have he : (2:ℝ)^(t*u) * (1/2:ℝ)^(t*u) = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((4:ℝ)^t * (1/2:ℝ)^(t*u)) * he

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Mixed.Erase.Packing.Random.Grid.Sweep
