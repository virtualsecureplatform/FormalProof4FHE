import FormalProof4FHE.LWE.GSWOneCircularCornerVertexFamily
import FormalProof4FHE.LWE.GSWOneCircularDirectFace

/-! # Sharing guesses while allowing every independent mismatch set -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSelfKey GSWSampling Restriction Orbit Prediction Interaction Extrapolate Tangent
open Tangent.Clique (guessAt)
open Tangent.Clique.Direct.Square (mix_score check_real check_uniform)

variable {q d n l : ℕ} [NeZero q] (I : List (Triangle.Index d))

def Free (S : Groups d) := ∀ u ∈ I, (Half.pair u).1 ∉ S ∨ (Half.pair u).2 ∉ S

def reuse (y : Bits d) (w : Tape d) : Tape d := fun u ↦ if u ∈ I then input y u else w u

theorem matched (s : Bits d) (S : Groups d) (i : Fin d) (hi : i ∉ S) :
    guessAt s S i = s i := by simp [guessAt, Parity.flipBy, Parity.combine, hi]

omit [NeZero q] in
theorem reuse_eq (s : Bits d) (S : Groups d) (hf : Free I S) (w : Tape d) :
    deviation (quarter q d) s (shuffle s (reuse I (guessAt s S) w)) =
      deviation (keep q I) s (shuffle s w) := by
  funext u
  by_cases hu : u ∈ I
  · rw [quarter_error]
    rcases hf u hu with ha | hb
    · simp [shuffle, move, reuse, hu, input, matched s S _ ha, deviation, keep]
    · simp [shuffle, move, reuse, hu, input, matched s S _ hb, deviation, keep]
  simp [deviation, keep, shuffle, reuse, hu]

variable (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) d (errorCount g n p)

def offer (y : Bits d) (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Tape d
  let v := reuse I y w
  reduce e g p D (X.1 + offset (quarter q d) e g p v,
    X.2 + spread e g p (base (quarter q d) v))

def conditional (s : Bits d) : ProbComp Bool := do
  let w ← $ᵗ Tape d
  let A ← $ᵗ Masks q d M
  let f ← ProbComp.sampleIID M χ
  reduce e g p D (A, vecMul (binaryEmbed s) A + internal e g p s +
    spread e g p (deviation (keep q I) s w) + f)

theorem offer_real (s : Bits d) (S : Groups d) (hf : Free I S) :
    evalDist (Twin.fixed χ M s >>= offer I e g p D (guessAt s S)) =
      evalDist (conditional I e g p χ D s) := by
  simp only [Twin.fixed, conditional, offer, bind_assoc, pure_bind]
  rw [rotate]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (shuffle s) (shuffle s).bijective]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let v := reuse I (guessAt s S) w
  let P := Equiv.addRight (offset (quarter q d) e g p v)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [P, Equiv.coe_addRight, v, vecMul_add,
    ← translated (quarter q d) e g p quarter_valid s (reuse I (guessAt s S) w),
    reuse_eq I s S hf]
  congr 2
  abel

theorem offer_uniform (y : Bits d) :
    evalDist (($ᵗ Raw) >>= offer I e g p D y) = evalDist (ideal g n p >>= D) := by
  rw [← uniform e g p (pure 0) D]
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d M (pure (0 : ZMod q))) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold offer
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Tape d) (by simp)]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let v := reuse I y w
  let P := Equiv.addRight ((offset (quarter q d) e g p v,
    spread e g p (base (quarter q d) v)) : Raw)
  exact evalDist_bind_bijective_uniform_cross P P.bijective (reduce e g p D)

noncomputable def bias (s : Bits d) :=
  (Pr[= true | conditional I e g p χ D s]).toReal - score (ideal g n p) D

theorem good_delta (s : Bits d) (S : Groups d) (hf : Free I S) :
    delta (Twin.fixed χ M s) ($ᵗ Raw) (offer I e g p D (guessAt s S)) =
      bias I e g p χ D s := by
  unfold delta score bias
  rw [probOutput_congr rfl (offer_real I e g p χ D s S hf),
    probOutput_congr rfl (offer_uniform I e g p D _)]
  rfl

theorem square_bound :
    ((perturbed (keep q I) e g p χ D).boolDistAdvantage (ideal g n p >>= D))^2 ≤
      𝔼 s, (bias I e g p χ D s)^2 := by
  have he : perturbed (keep q I) e g p χ D =
      (($ᵗ Bits d) >>= conditional I e g p χ D) := rfl
  refine le_trans ?_ (Tangent.mean_square (bias I e g p χ D))
  unfold ProbComp.boolDistAdvantage bias score
  rw [he, sq_abs, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Corner
