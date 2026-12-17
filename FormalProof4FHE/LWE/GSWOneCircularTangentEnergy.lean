import FormalProof4FHE.LWE.GSWOneCircularTangent

/-! # Signed averages and a second moment for the shared-vector simulation -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent
open Recycle Extrapolate

section Second
variable {α : Type} (S U : ProbComp α) (T : α → ProbComp Bool)

def gate (P : ProbComp Bool) (X : α) : ProbComp Bool := do
  let y ← P
  if y then T X else pure false

theorem gate_score (P : ProbComp Bool) :
    score S (gate T P) = (Pr[= true | P]).toReal * score S T := by
  have he : evalDist (S >>= gate T P) =
      evalDist (P >>= fun y ↦ if y then S >>= T else pure false) := by
    unfold gate
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun y ↦ ?_
    cases y <;> simp
  unfold score
  rw [probOutput_congr rfl he, probOutput_bind_eq_sum_fintype]
  simp

def square := signed 0 (gate T (S >>= T)) (gate T (U >>= T))

theorem square_delta : delta S U (square S U T) = (delta S U T)^2 / 2 := by
  rw [square, delta_signed]
  unfold delta
  simp only [gate_score, pow_zero]
  unfold score
  ring

end Second

variable {q d m : ℕ} [NeZero q] (a : ℕ) (e : Fin m ⊕ Fin (d-m) ≃ Fin d)
  (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)

noncomputable def value (z : Vec q d) :=
  score (Triangle.source a χ d) (shift a K z) - score ($ᵗ Raw) K

noncomputable def average (v : Vec q (d-m)) :=
  𝔼 w : Vec q m, value a χ K (pack e v w)

theorem origin :
    |value a χ K 0| =
      (Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) := by
  have he : shift a K 0 = K := by
    have hz : outer a (0 : Vec q d) = 0 := by ext; simp [outer]
    funext x
    simp [shift, hz]
  rw [value, he]
  rfl

theorem average_eq (v : Vec q (d-m)) :
    delta X Y (test a e K v) = average a e χ K v := by
  have hr := law a e χ K v
  have hu := uniform a e χ K v
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]
  unfold randomized average value score
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    Fintype.expect_eq_sum_div_card]

variable {β : Type} [Fintype β] [SampleableType β] (v : β → Vec q (d-m))

def pooled := Color.mix fun i ↦ square X Y (test a e K (v i))

theorem energy :
    𝔼 i, (average a e χ K (v i))^2 =
      2 * LearningWithErrors.realAdvantage (binary m N χ) (pooled a e χ K v) := by
  have he : delta X Y (pooled a e χ K v) = (𝔼 i, (average a e χ K (v i))^2) / 2 := by
    rw [pooled, Color.mix_delta]
    simp_rw [square_delta, average_eq]
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
    ring
  rw [advantage_eq_boolDistAdvantage]
  change _ = 2 * |delta X Y (pooled a e χ K v)|
  have hn : 0 ≤ 𝔼 i, (average a e χ K (v i))^2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rw [he, abs_of_nonneg (by positivity)]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent
