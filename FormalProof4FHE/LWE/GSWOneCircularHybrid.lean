import FormalProof4FHE.LWE.GSWOneCircularRestriction

/-! # A distributional hybrid for the fresh stored view -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Restriction
open GSWSelfKey GSWSampling GSWStoredSecurityView

theorem split_draw {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [SampleableType α] [SampleableType β] [SampleableType γ]
    (E : α × β ≃ γ) (K : γ → ProbComp Bool) :
    evalDist (($ᵗ α) >>= fun a ↦ ($ᵗ β) >>= fun b ↦ K (E (a,b))) =
      evalDist (($ᵗ γ) >>= K) := by
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product (first := α) (second := β))
    (fun x ↦ K (E x))
  simp only [bind_assoc, pure_bind] at h
  exact h.trans (evalDist_bind_bijective_uniform_cross E E.bijective K)

theorem rotate {α β γ : Type} (X : ProbComp α) (Y : ProbComp β) (Z : ProbComp γ)
    (K : α → β → γ → ProbComp Bool) :
    evalDist (X >>= fun a ↦ Y >>= fun b ↦ Z >>= K a b) =
      evalDist (Z >>= fun c ↦ X >>= fun a ↦ Y >>= fun b ↦ K a b c) := by
  rw [evalDist_bind_bind_swap Z X]
  exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _

variable {q d l n : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p

def reduce (X : BatchTranscript (ZMod q) d M) : ProbComp Bool := do
  let b ← $ᵗ (Fin l → Bool)
  let B ← $ᵗ Masks q l M
  liftObserver g n p D (extend e g p b B X)

def game (F : (Fin d → Bool) → Fin M → ZMod q) : ProbComp Bool := do
  let a ← $ᵗ (Fin d → Bool)
  let A ← $ᵗ Masks q d M
  let f ← ProbComp.sampleIID M χ
  reduce e g p D (A, vecMul (binaryEmbed a) A + F a + f)

def internal (a : Fin d → Bool) := Layout.cross g n p (hidden e a)

theorem full :
    evalDist (game e g p χ D (internal e g p)) = evalDist (real g n p χ >>= D) := by
  refine Eq.trans ?_ (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (real_normalized g n p χ) D).symm
  simp only [game, reduce, fixedRealView, GSWBinaryRandomization.realView, bind_assoc, pure_bind]
  conv_rhs => rw [← split_draw (join e Bool)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  let E := (masks (q := q) (m := M) e).trans (Equiv.subRight (shift e g p b))
  conv_rhs => rw [← split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hs := Layout.signal_eq g n p (join e Bool (a,b))
  unfold GSWMixedStoredView.shape GSWMixedStoredView.weight at hs
  rw [hs, extend_eq, internal, sub_add_cancel, add_assoc _ (vecMul _ (Layout.affine _ _ _))]
  rfl

theorem erased :
    evalDist (game e g p χ D 0) =
      evalDist (LearningWithErrors.realExperiment (binary d M χ) (reduce e g p D)) := by
  simp only [game, LearningWithErrors.realExperiment, LearningWithErrors.distr,
    binary, embeddedBatchProblem, bind_assoc, pure_bind, Pi.zero_apply, add_zero]
  exact evalDist_bind_bind_swap _ _ _

theorem uniform :
    evalDist (LearningWithErrors.randomExperiment (binary d M χ) (reduce e g p D)) =
      evalDist (ideal g n p >>= D) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, reduce, ideal, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  rw [rotate]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Fin l → Bool)) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) n M))]
  let E := (masks (q := q) (m := M) e).trans (Equiv.subRight (shift e g p b))
  conv_rhs => rw [← split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let V := (Equiv.addRight (vecMul (binaryEmbed b) B)).trans
    (Equiv.subRight (Layout.cross g n p (known e b)))
  exact evalDist_bind_bijective_uniform_cross V V.bijective
    (fun y ↦ liftObserver g n p D (E (A,B),y))

end FormalProof4FHE.LWE.GSWOneCircular.Restriction
