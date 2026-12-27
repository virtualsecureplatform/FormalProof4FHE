import FormalProof4FHE.LWE.GSWOneCircularAdditiveColumnsBasis

/-! # Point probabilities of linear observations of independent noise -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
open GSWSampling GSWSelfKey Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Sketch (Vec Bits Mask)

/-! ## Uniform noise on a chosen set of input coordinates -/

section

variable {q m : ℕ} [NeZero q]
local notation "Word" => ZMod q
local notation "Bod" => Vec q m
variable (χ : ProbComp (ZMod q))

noncomputable def marginal (S : Finset (Fin m)) (i : Fin m) (z : Word) :=
  if i ∈ S then (1:ℝ) / q else Pr[= z | χ].toReal

noncomputable def flat (S : Finset (Fin m)) (x : Bod) := ∏ i, marginal χ S i (x i)

theorem marginal_total (hh : Pr[⊥ | χ] = 0) (S : Finset (Fin m)) (i : Fin m) :
    (∑ z, marginal χ S i z) = 1 := by
  by_cases hi : i ∈ S
  · simp [marginal,hi,ZMod.card,NeZero.ne q]
  simp only [marginal,ite_eq_right hi,← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),
    sum_probOutput_eq_one hh,ENNReal.toReal_one]

theorem total (hh : Pr[⊥ | χ] = 0) (S : Finset (Fin m)) :
    (∑ x, flat χ S x) = 1 := by
  unfold flat
  rw [← Fintype.prod_sum (marginal χ S)]
  simp only [marginal_total χ hh,Finset.prod_const_one]

omit [NeZero q] in
theorem invariant (S : Finset (Fin m)) (z : Bod) (hz : ∀ j ∉ S, z j = 0) (x : Bod) :
    flat χ S (x+z) = flat χ S x := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [marginal,hi]
  simp [hz i hi]

omit [NeZero q] in
theorem dominate (S : Finset (Fin m)) {H : ℝ}
    (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q) (x : Bod) :
    Sketch.Noisy.mass χ x ≤ H^S.card * flat χ S x := by
  have hp : (∏ i : Fin m, if i ∈ S then H else 1) = H^S.card := by
    rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  rw [← hp,flat,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simpa only [marginal,ite_eq_left hi,mul_one_div] using hm (x i)
  simp [marginal,hi]

end

/-! ## Projection of a distribution invariant under lifts of every output -/

section

variable {J G : Type} [Fintype J] [Fintype G] [AddCommGroup J] [AddCommGroup G]
variable (L : J →+ G) (p : J → ℝ)

noncomputable def projected (g : G) := ∑ x, if L x = g then p x else 0

theorem projection (f : G → ℝ) :
    (∑ x, p x * f (L x)) = ∑ g, projected L p g * f g := by
  unfold projected
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (f := fun (g : G) (x : J) ↦ if L x = g then p x * f g else 0)]
  simp

theorem projected_total (hp : ∑ x, p x = 1) : (∑ g, projected L p g) = 1 := by
  simpa only [mul_one,hp] using (projection L p (fun _ ↦ 1)).symm

theorem projected_eq (hp : ∑ x, p x = 1)
    (hl : ∀ u, ∃ z, L z = u ∧ ∀ x, p (x+z) = p x) (g : G) :
    projected L p g = (1:ℝ) / Fintype.card G := by
  have he (u : G) : projected L p g = projected L p u := by
    obtain ⟨z,hz,h⟩ := hl (u-g)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x ↦ ?_
    have hh : L x + (u-g) = u ↔ L x = g := by
      rw [← add_sub_assoc,sub_eq_iff_eq_add',add_left_inj]
    simp only [Equiv.coe_addRight,map_add,hz,h,hh]
  have ha := projected_total L p hp
  have hs : (∑ _u : G, projected L p g) = 1 :=
    (Finset.sum_congr rfl fun u _ ↦ he u).trans ha
  rwa [eq_div_iff (by positivity),mul_comm,← nsmul_eq_mul,← Finset.card_univ,
    ← Finset.sum_const]

omit [Fintype G] in
theorem projected_le (r : J → ℝ) (B : ℝ) (h : ∀ x, p x ≤ B * r x) (g : G) :
    projected L p g ≤ B * projected L r g := by
  rw [projected,projected,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : L x = g
  · simpa only [ite_eq_left hx] using h x
  simp [hx]

end

/-! ## A point mass bound relative to the actual image of the measurement -/

section

variable {q m : ℕ} [NeZero q]
local notation "Bod" => Vec q m
variable (χ : ProbComp (ZMod q))

open Sketch.Noisy (mass normalized Law)

variable {G : Type} [Fintype G] [AddCommGroup G] (L : Vec q m →+ G)

theorem law : Law L (projected L (mass χ)) χ := by
  intro f
  rw [← projection]
  simp only [mass,ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]

theorem point (hh : Pr[⊥ | χ] = 0) {H : ℝ} (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q)
    (S : Finset (Fin m)) (hs : ∀ u, ∃ z, L z = u ∧ ∀ j ∉ S, z j = 0) (g : G) :
    projected L (mass χ) g ∈ Set.Icc (0:ℝ) (H^S.card / Fintype.card G) := by
  refine ⟨?_,?_⟩
  · exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) le_rfl
  have he : projected L (flat χ S) g = (1:ℝ) / Fintype.card G := by
    refine projected_eq L _ (total χ hh _) ?_ g
    intro u
    obtain ⟨z,hz,h⟩ := hs u
    exact ⟨z,hz,invariant χ S z h⟩
  refine (projected_le L _ _ _ (dominate χ S hm) g).trans_eq ?_
  rw [he,mul_one_div]

variable {d n : ℕ}

theorem image (hq : ∃ w : ℕ, q = 2^w) (M : Bod →+ Vec q d)
    (hh : Pr[⊥ | χ] = 0) {H : ℝ} (hH : 1 ≤ H)
    (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q) (g : M.range) :
    projected M.rangeRestrict (mass χ) g ∈
      Set.Icc (0:ℝ) (H^d / Fintype.card M.range) := by
  obtain ⟨S,hS,h⟩ := support hq M
  have hs (u : M.range) : ∃ z, M.rangeRestrict z = u ∧ ∀ j ∉ S, z j = 0 := by
    obtain ⟨x,rfl⟩ := M.rangeRestrict_surjective u
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨z,Subtype.ext he,hz⟩
  have hi := point χ M.rangeRestrict hh hm S hs g
  exact ⟨hi.1,hi.2.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hH hS) (by positivity))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
