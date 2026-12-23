import FormalProof4FHE.LWE.GSWOneCircularColorFamily

/-! # Successive cancellation by several assignments of rows to coordinates -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Color
open Interaction

variable {n d : ℕ} (c : Groups n → ℝ) (p : Fin n → Fin d)

noncomputable def sumOn (R : Groups n) :=
  ∑ S : Groups n, c S * monomialAt S R

def select (R : Groups n) (U : Groups d) :=
  R.filter fun i ↦ p i ∈ U

noncomputable def grouped (R : Groups n) (U : Groups d) :=
  sumOn c (select p R U)

theorem grouped_coeff (R : Groups n) (U : Groups d) :
    coeff (grouped c p R) U =
      ∑ S : Groups n, if S.image p = U then c S * monomialAt S R else 0 := by
  let g (V : Groups d) :=
    ∑ S : Groups n, if S.image p = V then c S * monomialAt S R else 0
  have hg (V : Groups d) : grouped c p R V = ∑ W ∈ V.powerset, g W := by
    unfold grouped sumOn g
    rw [Finset.sum_comm (s := V.powerset)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hs : S ⊆ select p R V ↔ S ⊆ R ∧ S.image p ⊆ V := by
      simp [select, Finset.subset_iff, forall_and]
    by_cases hv : S.image p ⊆ V <;> simp [monomialAt, hs, hv]
  change _ = g U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rw [coeff, hg, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl U))]
    have he : ∀ V : ↥(U.powerset.erase U), coeff (grouped c p R) V.val = g V.val := by
      intro V
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp V.property
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm,hne⟩)
    simp_rw [he]
    rw [Finset.sum_attach]
    ring

noncomputable def attenuate (r : ℕ) (S : Groups n) := occupancy r (S.image p) * c S

theorem grouped_tail (R : Groups n) (r : ℕ) :
    tail (grouped c p R) r = sumOn (attenuate c p r) R := by
  rw [weighted]
  simp_rw [grouped_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [sumOn, attenuate, mul_assoc]

noncomputable def sweep (r : ℕ) (L : List (Fin n → Fin d)) (S : Groups n) :=
  (L.map (fun f ↦ occupancy r (S.image f))).prod * c S

theorem sweep_cons (r : ℕ) (L : List (Fin n → Fin d)) :
    sweep c r (p :: L) = attenuate (sweep c r L) p r := by
  funext S
  simp [sweep, attenuate, mul_assoc]

theorem sweep_bound {r : ℕ} [NeZero r] (ε : ℝ) (he : 0 ≤ ε)
    (L : List (Fin n → Fin d))
    (hb : ∀ f ∈ L, ∀ R : Groups n, ∀ U : Labels r, U.card ≤ r →
      |response (grouped c f R) U| ≤ ε) (R : Groups n) :
    |sumOn c R - sumOn (sweep c r L) R| ≤ ((1 + 8^r)^L.length - 1) * ε := by
  induction L generalizing R with
  | nil => simp [sweep, sumOn]
  | cons f L ih =>
    have hi := ih (fun g hg ↦ hb g (List.mem_cons_of_mem _ hg))
    let b : ℝ := ((1 + 8^r)^L.length - 1) * ε
    have hU (U : Labels r) (hu : U.card ≤ r) :
        |response (grouped (sweep c r L) f R) U| ≤ ε + b := by
      have triangle (x y : ℝ) : |x| ≤ |y| + |x-y| := by
        simpa only [show y+(x-y) = x by ring] using abs_add_le y (x-y)
      refine (triangle _ (response (grouped c f R) U)).trans
        (add_le_add (hb f List.mem_cons_self R U hu) ?_)
      unfold response
      rw [← Finset.expect_sub_distrib]
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun φ _ ↦ ?_)
      rw [abs_sub_comm]
      exact hi _
    have hb' : 0 ≤ b := (abs_nonneg _).trans (hi R)
    have ht := bound _ (ε+b) (add_nonneg he hb') hU
    rw [grouped_tail, show grouped (sweep c r L) f R Finset.univ =
      sumOn (sweep c r L) R by simp [grouped, select]] at ht
    rw [sweep_cons, List.length_cons, pow_succ]
    refine (abs_sub_le _ (sumOn (sweep c r L) R) _).trans ((add_le_add (hi R) ht).trans ?_)
    unfold b
    exact le_of_eq (by ring)

theorem sweep_zero (r : ℕ) (L : List (Fin n → Fin d)) (S : Groups n)
    (h : ∃ f ∈ L, (S.image f).card ≤ r) : sweep c r L S = 0 := by
  obtain ⟨f,hf,hs⟩ := h
  have hz : occupancy r (S.image f) = 0 := by
    unfold occupancy
    exact Finset.expect_eq_zero fun φ _ ↦ ite_eq_right (not_lt.mpr
      (Finset.card_image_le.trans hs))
  unfold sweep
  rw [List.prod_eq_zero (List.mem_map.mpr ⟨f,hf,hz⟩), zero_mul]

end FormalProof4FHE.LWE.GSWOneCircular.Color
