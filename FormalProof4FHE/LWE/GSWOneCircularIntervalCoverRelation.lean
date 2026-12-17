import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBarrier
import FormalProof4FHE.LWE.GSWOneCircularWeightedProjection

/-! # Acceptance of the public certificate test on a binary LWE input -/

open Matrix OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier
open Tangent GSWSelfKey GSWQuadraticPreimage

variable {q n r : ℕ} [NeZero q] (u v : Fin n)
local notation "Raw" => BatchTranscript (ZMod q) n r
local notation "M" => Matrix (Fin n) (Fin r) (ZMod q)

omit [NeZero q] in
theorem inject (hu : u ≠ v) (s : Fin n → Bool) (hs : s u = true) (e : Fin r → ZMod q) :
    Function.Injective (fun A : M ↦ insertBody u v (A,binaryEmbed s ᵥ* A + e)) := by
  intro A B h
  have ho (i : Fin n) (hi : i ≠ u) (j) : A i j = B i j := by
    simpa only [insertBody,Matrix.of_apply,hi,ite_false] using congrArg (fun C ↦ C i j) h
  ext i j
  by_cases hi : i = u
  · subst i
    have he := congrArg (fun C ↦ C u j) h
    simp only [insertBody,Matrix.of_apply,ite_true,Pi.add_apply,ho _ (Ne.symm hu),
      add_left_inj,vecMul,dotProduct] at he
    rw [← sub_eq_zero,← Finset.sum_sub_distrib,Finset.sum_eq_single u] at he
    · simpa [binaryEmbed,hs,sub_eq_zero] using he
    · intro a _ ha
      rw [ho a ha,sub_self]
    · simp
  exact ho i hi j

def swap (X : Raw) : Raw := (insertBody u v X, X.1 u - X.1 v)

omit [NeZero q] in
theorem invol (hu : u ≠ v) : Function.Involutive (swap (q := q) (r := r) u v) := by
  intro X
  ext i j
  · by_cases hi : i = u <;> simp [swap,insertBody,hi,Ne.symm hu]
  · simp [swap,insertBody,Ne.symm hu]

variable (χ : ProbComp (ZMod q)) (g : Matrix (Fin n) (Fin r) (ZMod q) → Bool)

def test (u v : Fin n) (g : Matrix (Fin n) (Fin r) (ZMod q) → Bool) (X : Raw) := g (insertBody u v X)

theorem uniform (hu : u ≠ v) :
    evalDist (LearningWithErrors.uniformDistr (binary n r χ) >>= fun X ↦ pure (test u v g X)) =
      evalDist (g <$> ($ᵗ M)) := by
  rw [show LearningWithErrors.uniformDistr (binary n r χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  have he := evalDist_bind_bijective_uniform_cross _ (invol (q := q) (r := r) u v hu).bijective
    (fun X : Raw ↦ pure (g X.1))
  change evalDist (($ᵗ Raw) >>= fun X ↦ pure (g (swap u v X).1)) = _
  rw [he]
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind]
  simp only [bind_assoc,pure_bind,map_eq_bind_pure_comp,Function.comp_def]
  exact Joint.discard _ (fun _ ↦ $ᵗ (Fin r → ZMod q)) _

theorem present (hu : u ≠ v) (s : Fin n → Bool) (hs : s u = true) :
    evalDist (Twin.fixed χ r s >>= fun X ↦ pure (test u v g X)) =
      evalDist (g <$> ($ᵗ M)) := by
  simp only [Twin.fixed,bind_assoc,pure_bind]
  rw [evalDist_bind_bind_swap]
  refine Eq.trans ?_ (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID r χ) (by simp) (g <$> ($ᵗ M)))
  refine evalDist_bind_congr' _ fun e ↦ ?_
  have he := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inject u v hu s hs e,rfl⟩
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact (evalDist_bind_bijective_uniform_cross _ he (fun A ↦ pure (g A)))

def flip (u : Fin n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun s i ↦ if i = u then !s i else s i)
    (by intro s; funext i; by_cases h : i = u <;> simp [h])

theorem gap (hu : u ≠ v)
    (hz : ∀ (s : Fin n → Bool), s u = false → ∀ (A : M) e,
      e ∈ support (ProbComp.sampleIID r χ) →
      g (insertBody u v (A,binaryEmbed s ᵥ* A + e)) = false) :
    2 * Extrapolate.delta (LearningWithErrors.distr (binary n r χ))
        (LearningWithErrors.uniformDistr (binary n r χ)) (fun X ↦ pure (test u v g X)) =
      -Pr[= true | g <$> ($ᵗ M)].toReal := by
  let f := fun s : Fin n → Bool ↦
    Pr[= true | Twin.fixed χ r s >>= fun X ↦ pure (test u v g X)].toReal
  let p := Pr[= true | g <$> ($ᵗ M)].toReal
  have he (s : Fin n → Bool) : f s = if s u then p else 0 := by
    cases hs : s u
    · have hh : evalDist (Twin.fixed χ r s >>= fun X ↦ pure (test u v g X)) =
          evalDist (pure false : ProbComp Bool) := by
        simp only [Twin.fixed,bind_assoc,pure_bind]
        refine Eq.trans ?_ (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
          ($ᵗ M) (by simp) (pure false))
        refine evalDist_bind_congr' _ fun A ↦ ?_
        refine Eq.trans ?_ (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
          (ProbComp.sampleIID r χ) (by simp) (pure false))
        refine evalDist_bind_congr fun e he ↦ ?_
        rw [test,hz s hs A e he]
      unfold f
      rw [probOutput_congr rfl hh]
      simp
    · simp only [f,p,probOutput_congr rfl (present u v χ g hu s hs),ite_true]
  have hs : (𝔼 s, f s) + (𝔼 s, f s) = p := by
    conv_lhs => lhs; rw [Fintype.expect_equiv (flip u).symm f (fun s ↦ f (flip u s))
      (fun s ↦ by simp)]
    rw [← Finset.expect_add_distrib]
    have hp (s) : f (flip u s) + f s = p := by
      rw [he,he]
      change (if (if u = u then !s u else s u) then p else 0) + _ = p
      cases s u <;> simp
    simp only [hp,Finset.expect_const Finset.univ_nonempty]
  unfold Extrapolate.delta Extrapolate.score
  rw [probOutput_congr rfl (Joint.fixed χ _),probOutput_congr rfl (uniform u v χ g hu),
    Triangle.FreeMask.Extract.Projection.average]
  change 2 * ((𝔼 s, f s) - p) = -p
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Barrier
