import FormalProof4FHE.LWE.GSWOneCircularMaskPoolChoice

/-! # Exact kernel of the successive block differences -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique

variable {q d n : ℕ} [NeZero q] (e : LayoutAt d n)
  (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "V" => (Fin M → ZMod q)
local notation "Mat" => Masks q n M

noncomputable def cascade : List (LayoutAt d n) → (V → ℝ) →ₗ[ℝ] (V → ℝ)
  | [] => LinearMap.id
  | a :: l => (cascade l).comp (project a g p)

def fixed (F : V → ℝ) := ∀ x z, F (x + Orbit.spread e g p z) = F x

noncomputable def coveredSpace (l : List (LayoutAt d n)) :=
  Submodule.span ℝ {F : V → ℝ | ∃ a ∈ l, fixed a g p F}

variable (l : List (LayoutAt d n))

theorem kills (F : V → ℝ) (he : e ∈ l) (hf : fixed e g p F) : cascade g p l F = 0 := by
  induction l generalizing F with
  | nil => simp at he
  | cons a l ih =>
    rw [cascade, LinearMap.comp_apply]
    rcases List.mem_cons.mp he with rfl | h
    · have hz : project e g p F = 0 := by
        ext x
        change (F x - average e g p F x) / 2 = 0
        simp [average, hf x]
      rw [hz, map_zero]
    apply ih _ h
    intro x z
    change (F _ - average a g p F _) / 2 = (F _ - average a g p F _) / 2
    rw [hf]
    unfold average
    simp_rw [add_right_comm x (Orbit.spread e g p z), hf _ z]

theorem kernel : LinearMap.ker (cascade g p l) = coveredSpace g p l := by
  apply le_antisymm
  · intro G h
    rw [LinearMap.mem_ker] at h
    induction l generalizing G with
    | nil =>
      change G = 0 at h
      rw [h]
      exact Submodule.zero_mem _
    | cons a l ih =>
      rw [cascade, LinearMap.comp_apply] at h
      have hl : coveredSpace g p l ≤ coveredSpace g p (a :: l) :=
        Submodule.span_mono (by
          rintro _ ⟨b,hb,hf⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hf⟩)
      have ha : average a g p G ∈ coveredSpace g p (a :: l) :=
        Submodule.subset_span ⟨a, List.mem_cons_self, invariant a g p G⟩
      have he : (2 : ℝ) • project a g p G + average a g p G = G := by
        ext x
        change 2 * ((G x - average a g p G x) / 2) + average a g p G x = G x
        ring
      exact he ▸ (Submodule.add_mem _ (Submodule.smul_mem _ (2:ℝ) (hl (ih h))) ha)
  apply Submodule.span_le.mpr
  rintro G ⟨a,ha,hf⟩
  exact LinearMap.mem_ker.mpr (kills a g p l G ha hf)

variable (hg : 0 < g.levels) (χ : ProbComp (ZMod q)) (D : Observer g n p)
  (f : LayoutAt d n)

/-- The change from the simulated exterior to the real key, translated by x. -/
noncomputable def response (A : Mat) (s : Bits n) (x : V) :=
  smooth g p χ D A (vecMul (binaryEmbed s) A + Direct.signal g p s ∅ + x) -
  smooth g p χ D A (vecMul (binaryEmbed s) A + exterior f g p s + x)

theorem response_one (A : Mat) (s : Bits n) :
    response g p χ (residual e g p hg D) f A s =
      project e g p (response g p χ D f A s) := by
  funext x
  change _ = (response g p χ D f A s x - average e g p (response g p χ D f A s) x) / 2
  simp only [response, smooth_residual, smooth_average, average, Finset.expect_sub_distrib,
    add_assoc]
  ring

theorem response_rest (A : Mat) (s : Bits n) :
    response g p χ (rest g p hg l D) f A s =
      cascade g p l (response g p χ D f A s) := by
  induction l generalizing D with
  | nil => rfl
  | cons a l ih => rw [rest, ih, response_one, cascade, LinearMap.comp_apply]

theorem subtract (G : Mat → Bits n → V → ℝ)
    (h : ∀ A s, G A s ∈ coveredSpace g p l) :
    Direct.curve g p χ (rest g p hg l D) ∅ - 2 * gap f g p χ (rest g p hg l D) =
      𝔼 A, 𝔼 s, cascade g p l (response g p χ D f A s - G A s) 0 := by
  rw [identity]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun s _ ↦ ?_
  have hz := h A s
  rw [← kernel, LinearMap.mem_ker] at hz
  rw [map_sub, hz, sub_zero, ← response_rest g p l hg]
  simp only [response, add_zero]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
