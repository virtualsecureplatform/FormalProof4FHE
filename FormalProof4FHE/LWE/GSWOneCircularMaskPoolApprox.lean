import FormalProof4FHE.LWE.GSWOneCircularMaskPoolKernel

/-! # Approximation on random translates of the actual stored bodies -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "V" => (Fin M → ZMod q)
local notation "Mat" => Masks q n M

/-- Independently keep or translate by a uniform pivot shift at each block. -/
noncomputable def walk : List (LayoutAt d n) → (V → ℝ) → V → ℝ
  | [], F => F
  | a :: l, F => walk l (fun y ↦ (F y + average a g p F y) / 2)

variable (l : List (LayoutAt d n))

theorem dominate (F B : V → ℝ) (h : ∀ y, |F y| ≤ B y) (x : V) :
    |cascade g p l F x| ≤ walk g p l B x := by
  induction l generalizing F B with
  | nil => exact h x
  | cons a l ih =>
    rw [cascade, LinearMap.comp_apply, walk]
    apply ih
    intro y
    change |(F y - average a g p F y) / 2| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_sub _ _).trans (add_le_add (h y) ?_)
    unfold average
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun z _ ↦ h _)

variable (hg : 0 < g.levels) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (f : LayoutAt d n)

noncomputable def deviation (G : Mat → Bits n → V → ℝ) :=
  𝔼 A, 𝔼 s, walk g p l (fun y ↦ |response g p χ D f A s y - G A s y|) 0

theorem approximate (G : Mat → Bits n → V → ℝ) (h : ∀ A s, G A s ∈ coveredSpace g p l) :
    |Direct.curve g p χ (rest g p hg l D) ∅ - 2 * gap f g p χ (rest g p hg l D)| ≤
      deviation g p l χ D f G := by
  rw [subtract g p l hg χ D f G h, deviation]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun A _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact dominate g p l _ _ (fun _ ↦ le_rfl) 0

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {r : ℕ → ℕ}
  (F : ∀ k, LayoutAt (r k) (dimension k))
  (L : ∀ k, List (LayoutAt (r k) (dimension k)))
  (B : ∀ k, ViewObserver k)

theorem of_approximation (P : Polynomial ℕ) (hp : ∀ k, 4 * 2^(L k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost F L B k)))
    (G : ∀ k, Masks (modulus k) (dimension k) (count k) → Bits (dimension k) →
      (Fin (count k) → ZMod (modulus k)) → ℝ)
    (h : ∀ k A s, G k A s ∈ coveredSpace (native k) (publicSamples k) (L k))
    (ht : negligible (fun k ↦ ENNReal.ofReal (deviation (native k) (publicSamples k)
      (L k) (fresh k) (B k) (F k) (G k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (B k))) := by
  rw [circular_iff F L B P hp hc]
  refine negligible_of_le ?_ (negligible_polynomial_mul ht P)
  intro k
  rw [remaining, ← identity, abs_mul, abs_of_nonneg (by positivity :
    (0:ℝ) ≤ 2^(L k).length), ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ (ENNReal.ofReal_le_ofReal
    (approximate (native k) (publicSamples k) (L k) (Orbit.levels k)
      (fresh k) (B k) (F k) (G k) (h k)))
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hk := hp k
  exact_mod_cast (show 2^(L k).length ≤ P.eval k by omega)

theorem of_covered (P : Polynomial ℕ) (hp : ∀ k, 4 * 2^(L k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost F L B k)))
    (h : ∀ k A s, response (native k) (publicSamples k) (fresh k) (B k) (F k) A s ∈
      coveredSpace (native k) (publicSamples k) (L k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (B k))) := by
  rw [circular_iff F L B P hp hc]
  refine negligible_of_le ?_ hc
  intro k
  rw [remaining, ← identity, mixed, subtract (native k) (publicSamples k) (L k)
    (Orbit.levels k) (fresh k) (B k) (F k) _ (h k)]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
