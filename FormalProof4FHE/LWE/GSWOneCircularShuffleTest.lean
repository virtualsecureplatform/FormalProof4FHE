import FormalProof4FHE.LWE.GSWOneCircularSurvival
import Mathlib.GroupTheory.Perm.Fin

/-! # Sampling a balanced layout by a sequence of uniform swaps -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction Extrapolate

@[instance_reducible] def permSampler : (d : ℕ) → SampleableType (Equiv.Perm (Fin d))
  | 0 => inferInstance
  | d+1 =>
    letI := permSampler d
    SampleableType.ofEquiv Equiv.Perm.decomposeFin.symm

variable {d b m : ℕ} (e : Layouts d b m)

@[instance_reducible] def sampler : SampleableType (Layouts d b m) :=
  letI := permSampler d
  SampleableType.ofEquiv (Equiv.equivCongr e.symm (Equiv.refl (Fin d)))

variable {α : Type}

def draw (T : Layouts d b m → α → ProbComp Bool) (x : α) : ProbComp Bool :=
  letI := sampler e
  ($ᵗ Layouts d b m) >>= fun t ↦ T t x

noncomputable def avg (f : Layouts d b m → ℝ) :=
  (∑ t, f t) / Fintype.card (Layouts d b m)

theorem delta_draw (S U : ProbComp α) (T : Layouts d b m → α → ProbComp Bool) :
    delta S U (draw e T) = avg (fun t ↦ delta S U (T t)) := by
  let := sampler e
  unfold delta score draw avg
  rw [probOutput_bind_bind_swap S, probOutput_bind_bind_swap U,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.sum_sub_distrib, sub_div]

variable {q : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (r : ℕ)

local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)

def test := draw e fun t ↦ reduction (side t 0) (side t 1) a K r

noncomputable def remainder (b m r : ℕ) (f : Groups (d.choose 2) → ℝ) :=
  avg (fun t : Layouts d b m ↦ project t r f)

theorem identity (hn : 1*r^2 ≤ b) :
    (Sides.factor r : ℝ)^2 * delta X Y (test e a K r) =
      remainder b m r (coeff (Color.value a χ K)) - Color.value a χ K Finset.univ := by
  have he (t : Layouts d b m) :
      (Sides.factor r : ℝ)^2 * delta X Y (reduction (side t 0) (side t 1) a K r) =
        project t r (coeff (Color.value a χ K)) - Color.value a χ K Finset.univ := by
    rw [Internal.identity _ _ _ _ _ _ hn, Internal.survivors _ _ _ _ _ _ hn]
    rfl
  let _ : Nonempty (Layouts d b m) := ⟨e⟩
  have hp : (Fintype.card (Layouts d b m) : ℝ) ≠ 0 := by positivity
  rw [test, delta_draw, remainder, avg, avg, ← mul_div_assoc, Finset.mul_sum]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem comparison (hn : 1*r^2 ≤ b) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage
        (($ᵗ BatchTranscript (ZMod q) d (d.choose 2)) >>= K) -
      abs (remainder b m r (coeff (Color.value a χ K)))| ≤
      (Sides.factor r : ℝ)^2 *
        LearningWithErrors.realAdvantage (binary m (d.choose 2) χ) (test e a K r) := by
  rw [← Color.clean, advantage_eq_boolDistAdvantage]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [abs_sub_comm, ← identity e a χ K r hn, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
