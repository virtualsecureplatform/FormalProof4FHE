import FormalProof4FHE.LWE.GSWOneCircularReorderSecurity

/-! # Conditional differences from three conjunction tests on the same secret -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate Prediction GSWSelfKey

variable {α : Type} [Fintype α]

theorem both_score (S : ProbComp α) (A B : α → ProbComp Bool) :
    (Pr[= true | S >>= fun x ↦ S >>= both A B x]).toReal = score S A * score S B := by
  change score S (fun x ↦ S >>= both A B x) = _
  rw [expand,expand S A,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc]
  exact congrArg (fun v ↦ Pr[= x | S].toReal * v) (gate_score S B (A x))

variable {q d m : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
local notation "SmallBatch" => BatchTranscript (ZMod q) d m
local notation "R" => LearningWithErrors.distr (binary d (m+m) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (m+m) χ)

theorem cross (A B : SmallBatch → ProbComp Bool) :
    delta R U (Twin.run (both A B)) =
      (𝔼 s, score (Twin.fixed χ m s) A * score (Twin.fixed χ m s) B) -
        score ($ᵗ SmallBatch) A * score ($ᵗ SmallBatch) B := by
  have hr := Twin.real χ (both A B)
  have hu := Twin.uniform χ (both A B)
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  simp_rw [both_score]
  rfl

theorem contrast_bound (A B : SmallBatch → ProbComp Bool)
    (hu : score ($ᵗ SmallBatch) A = score ($ᵗ SmallBatch) B)
    (b : ℝ) (haa : |delta R U (Twin.run (both A A))| ≤ b)
    (hab : |delta R U (Twin.run (both A B))| ≤ b)
    (hbb : |delta R U (Twin.run (both B B))| ≤ b) :
    (𝔼 s, (score (Twin.fixed χ m s) A - score (Twin.fixed χ m s) B)^2) ≤ 4*b := by
  rw [cross,hu] at haa hab
  rw [cross] at hbb
  simp only [sub_sq]
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,sq,
    mul_assoc,← Finset.mul_expect]
  linarith only [le_of_abs_le haa,le_of_abs_le hbb,(abs_le.mp hab).1]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
