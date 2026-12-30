import FormalProof4FHE.LWE.GSWOneCircularPackedWitnessSecurity

/-! # Conditional squared variation for the reused subset sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RecycleVariance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open Recycle (mix Table Coins)
open TriangleCenter (yes)
open LeftoverHash (collisionProbability binarySubsetSum fiberSecondMoment)

/-! ## Conditional squared variation of a two-universal hash -/

section
variable {G : Type} [Fintype G] [SampleableType G] [Nonempty G]

theorem collision (p : ProbComp G) :
    4 * (tvDist p ($ᵗ G))^2 ≤ (Fintype.card G : ℝ) * collisionProbability p - 1 := by
  let N : ℝ := Fintype.card G
  have hn : 0 < N := by unfold N; positivity
  have hm : (∑ x, Pr[= x | p].toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (probOutput_le_one (mx := p) (x := x))),
      sum_probOutput_eq_one (by simp), ENNReal.toReal_one]
  have hp : 0 ≤ N * collisionProbability p - 1 := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : G ↦ (1:ℝ)) (fun x ↦ Pr[= x | p].toReal)
    simp only [one_mul,hm,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
    exact sub_nonneg.mpr hs
  have he := LeftoverHash.tvDist_uniform_le_of_collision p (N * collisionProbability p - 1)
    (by change _ ≤ _ / N; rw [le_div_iff₀ hn]; linarith)
  have hs := pow_le_pow_left₀ (tvDist_nonneg _ _) he 2
  rw [div_pow,Real.sq_sqrt hp] at hs
  change _ ≤ N * collisionProbability p - 1
  linarith only [hs]

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
  [SampleableType I]

theorem variance (h : A → I → G) (hh : LeftoverHash.IsTwoUniversal A I G h) :
    4 * (𝔼 a, tvDist (h a <$> ($ᵗ I)) ($ᵗ G) ^ 2) ≤
      (Fintype.card G:ℝ) / Fintype.card I := by
  let M : ℝ := Fintype.card A
  let N : ℝ := Fintype.card G
  let P : ℝ := Fintype.card I
  have hm : 0 < M := by unfold M; positivity
  have hn : 0 < N := by unfold N; positivity
  have hp : 0 < P := by unfold P; positivity
  have hs : (∑ a, fiberSecondMoment (h a)) ≤ M * P + M * P ^ 2 / N := by
    simpa only [fiberSecondMoment,M,N,P] using LeftoverHash.sum_fiber_card_sq_le h hh
  rw [Finset.mul_expect]
  refine (Finset.expect_le_expect fun a _ ↦ collision (h a <$> ($ᵗ I))).trans ?_
  simp only [LeftoverHash.collisionProbability_map_uniform_eq_fiberSecondMoment,
    Fintype.expect_eq_sum_div_card,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  change (N * (P⁻¹^2 * ∑ a, fiberSecondMoment (h a)) - M) / M ≤ N / P
  calc
    _ ≤ (N * (P⁻¹^2 * (M * P + M * P^2 / N)) - M) / M := by gcongr
    _ = _ := by field_simp; ring

end

/-! ## One error bound for every test after fixing the seed -/

section
variable {G : Type} [Fintype G] [AddCommGroup G] [SampleableType G] {r m : ℕ}

noncomputable def error (m : ℕ) (A : Table G r) :=
  m * tvDist (binarySubsetSum A <$> ($ᵗ (Fin r → Bool))) ($ᵗ G)

omit [Fintype G] in
theorem positive (m : ℕ) (A : Table G r) : 0 ≤ error m A :=
  mul_nonneg (Nat.cast_nonneg _) (tvDist_nonneg _ _)

theorem estimate (r m : ℕ) :
    4 * (𝔼 A : Table G r, (error m A)^2) ≤ (m:ℝ)^2 * (Fintype.card G / (2:ℝ)^r) := by
  have hh := variance (binarySubsetSum (D := Fin r) (G := G))
    LeftoverHash.binarySubsetSum_isTwoUniversal
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hh
  simp only [error,mul_pow,← Finset.mul_expect]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem tv (A : Table G r) :
    tvDist (mix A <$> ($ᵗ Coins r m)) ($ᵗ Table G m) ≤ error m A := by
  have hm : 𝒟[mix A <$> ($ᵗ Coins r m)] =
      𝒟[Fin.mOfFn m fun _ ↦ binarySubsetSum A <$> ($ᵗ (Fin r → Bool))] := by
    rw [← FiniteProduct.map_fin_mOfFn_const m ($ᵗ (Fin r → Bool)) (binarySubsetSum A)]
    exact (evalDist_map_eq_of_evalDist_eq
      (FiniteProduct.evalDist_sampleIID_uniform (alpha := Fin r → Bool) m) (mix A)).symm
  have hu : 𝒟[$ᵗ Table G m] = 𝒟[Fin.mOfFn m fun _ ↦ ($ᵗ G)] :=
    (FiniteProduct.evalDist_sampleIID_uniform m).symm
  unfold tvDist
  rw [hm,hu]
  have h := FiniteProduct.tvDist_fin_mOfFn_le_sum m
    (fun _ ↦ binarySubsetSum A <$> ($ᵗ (Fin r → Bool))) (fun _ ↦ ($ᵗ G))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,error,tvDist] using h

theorem apply (A : Table G r) (K : Table G m → ProbComp Bool) :
    |(𝔼 c : Coins r m, yes (K (mix A c))) - 𝔼 Y, yes (K Y)| ≤ error m A := by
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le K _ _).trans (tv A))
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind] at he
  simpa only [yes,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.RecycleVariance
