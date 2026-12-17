import FormalProof4FHE.LWE.GSWOneCircularStoredParityLow

/-! # Averaging the noise bound over independent body translations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling
open Overlap (count parity count_label choose choice_bind agree agreement wrong)

variable {q n m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Tape" => Fin m → ZMod q
local notation "Masks" => Matrix (Fin n) (Fin m) (ZMod q)
variable (K : BatchTranscript (ZMod q) n m → ProbComp Bool)


theorem average {α : Type} [Fintype α] [SampleableType α] (F : α → ProbComp Bool) :
    (Pr[= true | ($ᵗ α) >>= F]).toReal = 𝔼 x, (Pr[= true | F x]).toReal := by
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]

theorem uniform_body (A : Masks) (b : Tape) :
    evalDist (($ᵗ (Tape)) >>= fun Y ↦ translate a K Y (A,b)) =
      evalDist (($ᵗ (Tape)) >>= fun Y ↦ K (A,Y)) := by
  unfold translate high smear
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Tape)) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := (Equiv.addLeft b).trans (Equiv.addRight ((2 : ZMod q)^a • z))
  exact evalDist_bind_bijective_uniform_cross E E.bijective (fun Y ↦ K (A,Y))

variable (s : Bits n) (f : Fin m → ZMod q)

theorem uniform_average :
    evalDist (($ᵗ (Tape)) >>= fun Y ↦ draw χ s f >>= translate a K Y) =
      evalDist (($ᵗ Raw) >>= K) := by
  rw [evalDist_bind_bind_swap]
  simp only [draw, bind_assoc, pure_bind]
  rw [evalDist_bind (($ᵗ Raw)), ← FiniteProduct.evalDist_independent_uniform_product,
    ← evalDist_bind]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID m χ) (by simp)]
  refine evalDist_bind_congr' _ fun e ↦ ?_
  exact uniform_body a K A _

variable (R rounds : ℕ)
local notation "W" => UniformInterval.sample q R rounds

theorem high_uniform :
    (draw W s f >>= high a K).boolDistAdvantage (($ᵗ Raw) >>= K) ≤
      Reduction.loss m R rounds (2^a) := by
  unfold ProbComp.boolDistAdvantage
  rw [abs_sub_comm, ← probOutput_congr rfl (uniform_average a W K s f), average,
    ← Finset.expect_const (s := Finset.univ (α := Tape)) Finset.univ_nonempty
      (Pr[= true | draw W s f >>= high a K]).toReal,
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun Y _ ↦
    translate_cost a K R rounds s f Y)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
