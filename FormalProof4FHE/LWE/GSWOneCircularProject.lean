import FormalProof4FHE.LWE.GSWOneCircularRestore

/-! # Exact binary LWE advantage under projection of mask rows -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Project
open GSWSelfKey Restriction Prediction

variable {q h d l m : ℕ} [NeZero q] (e : Fin h ⊕ Fin l ≃ Fin d)
  (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) h m → ProbComp Bool)

local notation "V" => (Fin m → ZMod q)

/-- Drop the last block of mask coordinates without touching the bodies. -/
def test (X : BatchTranscript (ZMod q) d m) :=
  K (((masks e).symm X.1).1, X.2)

def zeroBits (l : ℕ) : Bits l := fun _ ↦ false

theorem random_body (b : Bits l) (hb : b ≠ zeroBits l) (z : V) (L : V → ProbComp Bool) :
    evalDist (($ᵗ Masks q l m) >>= fun B ↦ L (z + vecMul (binaryEmbed b) B)) =
      evalDist (($ᵗ V) >>= L) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have ht : b i = true := by simpa [zeroBits] using hi
  let U (v : V) : Masks q l m := fun j ↦ if j = i then v else 0
  have hu (v : V) : vecMul (binaryEmbed b) (U v) = v := by
    funext j
    simp [vecMul, dotProduct, U, ite_apply, mul_ite, binaryEmbed, ht]
  conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ V) (by simp)]
  have swap (v : V) :
      evalDist (($ᵗ Masks q l m) >>= fun B ↦ L (z + vecMul (binaryEmbed b) B)) =
      evalDist (($ᵗ Masks q l m) >>= fun B ↦ L (z + vecMul (binaryEmbed b) B + v)) := by
    let E := Equiv.addRight (U v)
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    simp only [E, Equiv.coe_addRight, vecMul_add, hu, add_assoc]
  refine Eq.trans (evalDist_bind_congr' _ swap) ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Masks q l m) (by simp)]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let E := Equiv.addLeft (z + vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross E E.bijective L

def branch (b : Bits l) : ProbComp Bool := do
  let x ← $ᵗ Bits h
  let A ← $ᵗ Masks q h m
  let B ← $ᵗ Masks q l m
  let f ← ProbComp.sampleIID m χ
  K (A, vecMul (binaryEmbed x) A + vecMul (binaryEmbed b) B + f)

theorem real :
    evalDist (LearningWithErrors.realExperiment (binary d m χ) (test e K)) =
      evalDist (($ᵗ Bits l) >>= branch χ K) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, test, bind_assoc, pure_bind]
  unfold branch
  rw [evalDist_bind_bind_swap]
  conv_lhs => rw [← split_draw (join e Bool)]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun x ↦ evalDist_bind_congr' _ fun b ↦ ?_
  conv_lhs => rw [← split_draw (masks e)]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun B ↦ ?_
  rw [joined, Equiv.symm_apply_apply]

theorem uniform :
    evalDist (LearningWithErrors.randomExperiment (binary d m χ) (test e K)) =
      evalDist (LearningWithErrors.randomExperiment (binary h m χ) K) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, test, bind_assoc, pure_bind]
  conv_lhs => rw [← split_draw (masks e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simp only [Equiv.symm_apply_apply]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem hit :
    evalDist (branch χ K (zeroBits l)) =
      evalDist (LearningWithErrors.realExperiment (binary h m χ) K) := by
  have hz : (binaryEmbed (zeroBits l) : Fin l → ZMod q) = 0 := by
    funext i; simp [binaryEmbed, zeroBits]
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, bind_assoc, pure_bind, branch, hz, zero_vecMul, add_zero]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun x ↦ evalDist_bind_congr' _ fun A ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem miss (b : Bits l) (hb : b ≠ zeroBits l) :
    evalDist (branch χ K b) =
      evalDist (LearningWithErrors.randomExperiment (binary h m χ) K) := by
  simp only [LearningWithErrors.randomExperiment, LearningWithErrors.uniformDistr, binary,
    embeddedBatchProblem, branch, bind_assoc, pure_bind]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits h) (by simp)]
  refine evalDist_bind_congr' _ fun x ↦ evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID m χ) (by simp)]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp_rw [add_right_comm (vecMul (binaryEmbed x) A) _ f]
  exact random_body b hb _ (fun y ↦ K (A,y))

theorem cost :
    LearningWithErrors.realAdvantage (binary h m χ) K =
      2^l * LearningWithErrors.realAdvantage (binary d m χ) (test e K) := by
  rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real e χ K), probOutput_congr rfl (uniform e χ K),
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  let u := (Pr[= true | LearningWithErrors.randomExperiment (binary h m χ) K]).toReal
  have hh : (∑ b : Bits l, ((Pr[= true | branch χ K b]).toReal - u)) =
      (Pr[= true | LearningWithErrors.realExperiment (binary h m χ) K]).toReal - u := by
    rw [Finset.sum_eq_single (zeroBits l), probOutput_congr rfl (hit (l := l) χ K)]
    · intro b _ hb
      rw [probOutput_congr rfl (miss χ K b hb)]
      exact sub_self _
    · simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hh ⊢
  rw [← hh, ← abs_of_pos (by positivity : (0:ℝ) < 2^l), ← abs_mul]
  congr 1
  unfold u
  rw [abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.Project
