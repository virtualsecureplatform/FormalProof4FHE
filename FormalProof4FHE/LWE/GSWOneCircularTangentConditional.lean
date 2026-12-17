import FormalProof4FHE.LWE.GSWOneCircularTangentTwin

/-! # Conditional squared gap, retaining both the secret and the shared vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
open Recycle Restriction Extrapolate Prediction GSWSelfKey

variable {q d n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))

section Generic
local notation "Raw" => BatchTranscript (ZMod q) d n
variable (T : BatchTranscript (ZMod q) d n → ProbComp Bool)

def check := run (compare ($ᵗ Raw) T)

theorem conditional_square :
    delta (LearningWithErrors.distr (binary d (n+n) χ))
      (LearningWithErrors.uniformDistr (binary d (n+n) χ)) (check T) =
        (𝔼 s : Bits d, (delta (fixed χ n s) ($ᵗ Raw) T)^2) / 4 := by
  have hr := real χ (compare ($ᵗ Raw) T)
  have hu := uniform χ (compare ($ᵗ Raw) T)
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score check
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  simp_rw [compare_score]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  have hc : (Fintype.card (Bits d) : ℝ) ≠ 0 := by positivity
  unfold delta score
  field_simp
  ring

end Generic

variable (a : ℕ) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def translate (g : Vec q d) (X : Raw) := K (X.1 + slope a g, X.2 + outer a g)

def clean (s : Bits d) : ProbComp Raw := do
  let X ← fixed χ N s
  return (X.1, X.2 + Triangle.signal a s)

noncomputable def bias (s : Bits d) (z : Vec q d) :=
  score (clean χ a s) (shift a K z) - score ($ᵗ Raw) K

theorem translate_real (s : Bits d) (g : Vec q d) :
    evalDist (fixed χ N s >>= translate a K g) =
      evalDist (clean χ a s >>= shift a K (g + binaryEmbed s)) := by
  simp only [clean, fixed, bind_assoc, pure_bind]
  let E := Equiv.addRight (slope a g)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [translate, shift, E, Equiv.coe_addRight, vecMul_add]
  rw [← phase a s g]
  congr 2
  abel

theorem translate_uniform (g : Vec q d) :
    evalDist (($ᵗ Raw) >>= translate a K g) = evalDist (($ᵗ Raw) >>= K) := by
  let E := Equiv.addRight ((slope a g, outer a g) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

theorem translate_delta (s : Bits d) (g : Vec q d) :
    delta (fixed χ N s) ($ᵗ Raw) (translate a K g) = bias χ a K s (g + binaryEmbed s) := by
  unfold delta bias score
  rw [probOutput_congr rfl (translate_real χ a K s g),
    probOutput_congr rfl (translate_uniform a K g)]

variable {β : Type} [Fintype β] [SampleableType β] (G : β → Vec q d)

def test := Color.mix fun i ↦ check (translate a K (G i))

noncomputable def energy :=
  𝔼 i, 𝔼 s : Bits d, (bias χ a K s (G i + binaryEmbed s))^2

theorem exact_energy :
    energy χ a K G =
      4 * LearningWithErrors.realAdvantage (binary d (N+N) χ) (test a K G) := by
  let S := LearningWithErrors.distr (binary d (N+N) χ)
  let U := LearningWithErrors.uniformDistr (binary d (N+N) χ)
  have he : delta S U (test a K G) = energy χ a K G / 4 := by
    rw [test, Color.mix_delta, energy]
    unfold S U
    simp_rw [conditional_square, translate_delta]
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
    ring
  have hn : 0 ≤ energy χ a K G :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rw [advantage_eq_boolDistAdvantage]
  change _ = 4 * |delta S U (test a K G)|
  rw [he, abs_of_nonneg (by positivity)]
  ring

theorem uniform_energy :
    (𝔼 s : Bits d, 𝔼 z : Vec q d, (bias χ a K s z)^2) =
      4 * LearningWithErrors.realAdvantage (binary d (N+N) χ) (test a K id) := by
  rw [← exact_energy, energy]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight (binaryEmbed s : Vec q d))
    (fun z ↦ (bias χ a K s z)^2)).symm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
