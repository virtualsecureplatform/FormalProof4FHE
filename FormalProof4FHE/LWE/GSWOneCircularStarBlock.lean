import FormalProof4FHE.LWE.GSWOneCircularStar

/-! # Keeping the exterior products in the one-bit prediction game -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Star
open GSWSelfKey GSWSampling Restriction GSWStoredSecurityView

variable {q n d m l : ℕ} [NeZero q] (e : Fin d ⊕ Fin 1 ≃ Fin n)
  (h : Fin m ⊕ Fin l ≃ Fin d) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p
local notation "Bits" => (Fin l → Bool)

variable (S : (Fin l → Bool) → Masks q d (errorCount g n p))
  (C : (Fin l → Bool) → Fin (errorCount g n p) → ZMod q)

/-- A phase affine in the m hidden bits, with coefficients depending on
the other l bits. The reduction samples these l bits once for all rows. -/
def affinePhase (s : Fin d → Bool) :=
  let b := ((join h Bool).symm s).2
  vecMul (binaryEmbed s) (S b) + C b

def simulate (X : BatchTranscript (ZMod q) m M) : ProbComp Bool := do
  let b ← $ᵗ Bits
  let B ← $ᵗ Masks q l M
  reduce e g p D (masks h (X.1,B) - S b, X.2 + vecMul (binaryEmbed b) B + C b)

theorem simulate_real :
    evalDist (LearningWithErrors.realExperiment (binary m M χ) (simulate e h g p D S C)) =
      evalDist (game e g p χ D (affinePhase h g p S C)) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, bind_assoc, pure_bind, game, simulate]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← split_draw (join h Bool)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  let E := (masks (q := q) (m := M) h).trans (Equiv.subRight (S b))
  conv_rhs => rw [← split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ evalDist_bind_congr' _ fun f ↦ ?_
  rw [show E (A,B) = masks h (A,B) - S b from rfl, vecMul_sub, joined]
  simp only [affinePhase, Equiv.symm_apply_apply]
  congr 3
  abel

theorem simulate_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary m M χ) (simulate e h g p D S C)) =
      evalDist (ideal g n p >>= D) := by
  refine Eq.trans ?_ (Restriction.uniform e g p χ D)
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, simulate, bind_assoc, pure_bind]
  rw [rotate]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  let E := (masks (q := q) (m := M) h).trans (Equiv.subRight (S b))
  conv_rhs => rw [← split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let U := (Equiv.addRight (vecMul (binaryEmbed b) B)).trans (Equiv.addRight (C b))
  exact evalDist_bind_bijective_uniform_cross U U.bijective
    (fun y ↦ reduce e g p D (E (A,B),y))

theorem affine_bias :
    2 * biasWith e g p χ D (affinePhase h g p S C) =
      LearningWithErrors.realAdvantage (binary m M χ) (simulate e h g p D S C) := by
  rw [twice_with, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (simulate_real e h g p χ D S C),
    probOutput_congr rfl (simulate_uniform e h g p χ D S C)]

def pad (x : Fin d → ZMod q) := join e _ (x,0)

omit [NeZero q] in
theorem pad_split (a : Fin m → Bool) (b : Bits) :
    Restriction.hidden (q := q) e (join h Bool (a,b)) =
      pad e (Restriction.hidden h a) + pad e (known h b) := by
  unfold Restriction.hidden
  rw [Restriction.split h a b]
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [pad, join, Restriction.hidden]

omit [NeZero q] in
theorem project (s : Fin d → Bool) (A : Masks q n M) :
    vecMul (Restriction.hidden e s) A =
      vecMul (binaryEmbed s) (((masks e).symm A).1) := by
  obtain ⟨⟨P,Q⟩, rfl⟩ := (masks e).surjective A
  rw [Equiv.symm_apply_apply]
  funext j
  unfold vecMul dotProduct
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have ha (i : Fin d) : masks e (P,Q) (e (.inl i)) = P i := by
    change join e _ (P,Q) _ = _
    simp [join]
    rfl
  simp [Restriction.hidden, join, ha]

def slopes (b : Bits) :=
  ((masks e).symm (derivative g p (pad e (known h b)))).1

def constants (b : Bits) := -Layout.cross g n p (pad e (known h b))

def interior (s : Fin d → Bool) :=
  Layout.cross g n p (pad e (Restriction.hidden h ((join h Bool).symm s).1))

def exterior := internal e g p - interior e h g p

theorem exterior_eq :
    exterior e h g p = affinePhase h g p (slopes e h g p) (constants e h g p) := by
  funext s
  obtain ⟨⟨a,b⟩,rfl⟩ := (join h Bool).surjective s
  simp only [exterior, Pi.sub_apply, internal, interior, affinePhase, Equiv.symm_apply_apply,
    pad_split, polar, slopes, constants]
  rw [← pad_split, project]
  abel

def exteriorTest := simulate e h g p D (slopes e h g p) (constants e h g p)

theorem exterior_bias :
    2 * biasWith e g p χ D (exterior e h g p) =
      LearningWithErrors.realAdvantage (binary m M χ) (exteriorTest e h g p D) := by
  rw [exterior_eq]
  exact affine_bias e h g p χ D _ _

/-- Only the change in the success probability of the same tester matters.
The two experiments use exactly the same choice of target bit. -/
noncomputable def changeGap :=
  (BinaryGuessCheck.game (source e g p χ) true (check e g p D)).boolDistAdvantage
    (BinaryGuessCheck.game (sourceWith χ (affinePhase h g p S C)) true (check e g p D))

theorem transfer :
    |advantage g n p χ D - 2 * changeGap e h g p χ D S C| ≤
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) +
      LearningWithErrors.realAdvantage (binary m M χ) (simulate e h g p D S C) := by
  refine (abs_sub_le _ (2 * bias e g p χ D) _).trans
    (add_le_add (comparison e g p χ D) ?_)
  rw [← affine_bias, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold bias biasWith changeGap ProbComp.boolDistAdvantage source
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

section Family

variable {d' m' l' : ℕ → ℕ}
  (E : ∀ k, Fin (d' k) ⊕ Fin 1 ≃ Fin (dimension k))
  (H : ∀ k, Fin (m' k) ⊕ Fin (l' k) ≃ Fin (d' k))
  (O : ∀ k, ViewObserver k)

noncomputable def exteriorCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (m' k) (count k) (narrow k))
    (NoiseFlooding.reduction (fresh k)
      (exteriorTest (E k) (H k) (native k) (publicSamples k) (O k)))

noncomputable def interiorGap (k : ℕ) :=
  changeGap (E k) (H k) (native k) (publicSamples k) (fresh k) (O k)
    (slopes (E k) (H k) (native k) (publicSamples k))
    (constants (E k) (H k) (native k) (publicSamples k))

theorem circular_iff_interior
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (he : negligible (fun k ↦ ENNReal.ofReal (exteriorCost E H O k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (interiorGap E H O k)) := by
  have hw := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (O k)) hz
  have hb := wide_negligible (r := m')
    (fun k ↦ exteriorTest (E k) (H k) (native k) (publicSamples k) (O k)) he
  have ht : negligible (fun k ↦ ENNReal.ofReal
      |SingleScale.fullGap O k - 2 * interiorGap E H O k|) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hw hb)
    intro k
    exact ENNReal.ofReal_le_ofReal (transfer (E k) (H k) (native k)
      (publicSamples k) (fresh k) (O k) _ _)
  change negligible (fun k ↦ ENNReal.ofReal (SingleScale.fullGap O k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf ht)
    intro k
    have hp : 0 ≤ interiorGap E H O k := abs_nonneg _
    exact ENNReal.ofReal_le_ofReal (by
      linarith [neg_le_abs (SingleScale.fullGap O k - 2 * interiorGap E H O k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hg hg) ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (by
      linarith [le_abs_self (SingleScale.fullGap O k - 2 * interiorGap E H O k)])

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Star
