import FormalProof4FHE.LWE.GSWOneCircularTangentCliqueFamily

/-! # Guessing only on a prescribed set of coordinates -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Recycle Restriction Prediction GSWSelfKey Interaction Extrapolate

variable {q d n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool)
local notation "N" => n.choose 2
local notation "Raw" => BatchTranscript (ZMod q) n (n.choose 2)

noncomputable def thin (F : Groups n → ℝ) (S : Groups n) := 𝔼 T : Groups n, F (S ∩ T)

def control (S : Groups n) (s : Bits n) :=
  Color.mix fun g : Bits n ↦ Twin.translate a K (guesses (replace S s g))

def single (d : ℕ) (S : Groups n) : Prefix.Test q d N :=
  if h : d ≤ S.card then Prefix.padWith (layout h) (control a K S)
  else fun _ ↦ pure false

omit [NeZero q] in
theorem selected (s : Bits n) (S T : Groups n) :
    replace S s (guessAt s T) = guessAt s (S ∩ T) := by
  funext i
  by_cases hi : i ∈ S <;> simp [replace, guessAt, Parity.flipBy, Parity.combine, hi]

theorem conditional (S : Groups n) (s : Bits n) :
    delta (Twin.fixed χ N s) ($ᵗ Raw) (control a K S s) =
      𝔼 T : Groups n, Twin.bias χ a K s (offset s (S ∩ T)) := by
  rw [control, Color.mix_delta]
  symm
  refine Fintype.expect_equiv (guessAt s) _ _ fun T ↦ ?_
  rw [selected, Twin.translate_delta, guess_offset]

theorem common (S : Groups n) (s : Bits n) :
    evalDist (($ᵗ Raw) >>= control a K S s) = evalDist (($ᵗ Raw) >>= K) := by
  unfold control Color.mix
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits n) (by simp)]
  exact evalDist_bind_congr' _ fun _ ↦ Twin.translate_uniform _ _ _

theorem single_eq (S : Groups n) (hs : d ≤ S.card) :
    delta (LearningWithErrors.distr (binary d N χ)) (LearningWithErrors.uniformDistr (binary d N χ))
      (single a K d S) = thin (Clique.response χ a K) S := by
  have hr := Prefix.realWith (layout hs) χ (control a K S) (by
    intro x y
    unfold control
    simp_rw [independent hs x y])
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d N χ)
      (Prefix.padWith (layout hs) (control a K S))) = evalDist (($ᵗ Raw) >>= K) := by
    rw [Prefix.uniformWith]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits (n-d)) (by simp)]
    exact evalDist_bind_congr' _ fun _ ↦ common _ _ _ _
  have he : evalDist (Pair.instanceDraw n N χ >>= fun x ↦ control a K S x.1 x.2) =
      evalDist (do
        let s ← $ᵗ Bits n
        Twin.fixed χ N s >>= control a K S s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  rw [thin]
  unfold Clique.response
  rw [Finset.expect_comm]
  simp_rw [← conditional]
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  rw [single, dite_eq_left hs]
  unfold delta score
  rw [probOutput_congr rfl (hr.trans he), probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card]
  simp_rw [probOutput_congr (rfl : true = true) (common a K S _)]
  rw [Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
