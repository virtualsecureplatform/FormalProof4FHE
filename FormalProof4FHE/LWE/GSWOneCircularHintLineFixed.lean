import FormalProof4FHE.LWE.GSWOneCircularHintLineMasks

/-! # One fixed-pair test on uniform public masks -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, MaskSearch k (r k)) (L : ℕ → ℕ) (P : Polynomial ℕ)

def fixed (k : ℕ) (a : VecAt k) (B : Fraction.Masks k (r k)) :=
  check f (readMasks H) L k (prepend a B,0)

def scarce (k : ℕ) (a : VecAt k) :=
  ((P.eval k:ℕ):ℝ) * Pr[fixed f H L k a | $ᵗ Fraction.Masks k (r k)].toReal < 1

theorem rotate (k : ℕ) (i j : Fin (dimension k)) (a : VecAt k) :
    Pr[accepts f H L k i j a | $ᵗ Fraction.Masks k (r k)] =
      Pr[fixed f H L k (a ∘ Pair.move (first k) (second k) i j) |
        $ᵗ Fraction.Masks k (r k)] := by
  let σ := Pair.move (first k) (second k) i j
  let E : Equiv.Perm (Fraction.Masks k (r k)) := Pair.rows σ
  let F := fixed f H L k (a ∘ σ)
  have h := probEvent_congr' (p := F) (q := F) (fun _ _ ↦ Iff.rfl)
    (evalDist_map_bijective_uniform_cross (α := Fraction.Masks k (r k))
      (β := Fraction.Masks k (r k)) E E.bijective)
  rw [probEvent_map] at h
  exact h

theorem failure_bound (k : ℕ) :
    Pr[fun a ↦ ¬ good f H L P k a | $ᵗ VecAt k] ≤
      (dimension k : ℝ≥0∞)^2 * Pr[scarce f H L P k | $ᵗ VecAt k] := by
  let E := fun ij : Fin (dimension k) × Fin (dimension k) ↦
    Equiv.arrowCongr (Pair.move (first k) (second k) ij.1 ij.2).symm
      (Equiv.refl (ZMod (modulus k)))
  let F := scarce f H L P k
  let B := fun ij a ↦ F (E ij a)
  have hb (ij) : Pr[B ij | $ᵗ VecAt k] = Pr[F | $ᵗ VecAt k] := by
    have h := probEvent_congr' (p := F) (q := F) (fun _ _ ↦ Iff.rfl)
      (evalDist_map_bijective_uniform_cross (α := VecAt k) (β := VecAt k) (E ij) (E ij).bijective)
    rw [probEvent_map] at h
    exact h
  refine le_trans (b := ∑ ij, Pr[B ij | $ᵗ VecAt k]) ?_ ?_
  · refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ ($ᵗ VecAt k) B)
    apply probEvent_mono''
    intro a h
    unfold good at h
    push Not at h
    obtain ⟨i,j,_,hh⟩ := h
    rw [rotate] at hh
    refine ⟨(i,j),Finset.mem_univ _,?_⟩
    change F (E (i,j) a)
    have he : E (i,j) a = a ∘ Pair.move (first k) (second k) i j := rfl
    rw [he]
    exact hh
  · simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, pow_two, F, le_refl]

theorem enough (k : ℕ) (h : (dimension k : ℝ)^2 *
    Pr[scarce f H L P k | $ᵗ VecAt k].toReal ≤ 1/2) :
    1 ≤ 2 * favorable f (readMasks H) L P k := by
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) probEvent_ne_top)
    (failure_bound f H L P k)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hb
  have ht := congrArg ENNReal.toReal (probEvent_compl ($ᵗ VecAt k) (good f H L P k))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  rw [favorable_eq]
  linarith

theorem circular_of_fixed (Q : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hl : ∀ᶠ k in Filter.atTop, L k ≤ Q.eval k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k : ℝ)^2 *
      Pr[scarce f H L P k | $ᵗ VecAt k].toReal ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := size r P) (I := Grid L)
        (Line.family (baseAt f (readMasks H) L P) (slopeAt f (readMasks H) L P) L)
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  apply circular_of_retry f (readMasks H) L P Q 2 D hl _ hz hc
  filter_upwards [hp] with k h
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact enough f H L P k h

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
