import FormalProof4FHE.LWE.GSWOneCircularPairRefresh

/-! # An independent flip tape from one extra helper mask -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open Product GSWSelfKey GSWBinaryRandomization Prediction Restriction Tangent

variable {q n r : ℕ} [NeZero q] (hq : 2 ∣ q) (χ : ProbComp (ZMod q)) (s : Bits n)

def seed (A : Masks q n 1) : Bits n := fun i ↦ decide ((A i 0).val % 2 = 1)

def shift (b : Bits n) : Masks q n 1 := fun i _ ↦ if b i then 1 else 0

include hq in
theorem seed_shift (A : Masks q n 1) (b : Bits n) :
    seed (A + shift b) = GSWBinaryRandomization.flip b (seed A) := by
  funext i
  cases hb : b i
  · simp [seed, shift, hb, GSWBinaryRandomization.flip, MultiKeyAffine.maskedBit]
  have ht : (A i 0 + 1).val % 2 = ((A i 0).val + 1) % 2 := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_mod_of_dvd _ hq,
      Nat.mod_eq_of_lt (show 1 < q from Nat.lt_of_succ_le (Nat.le_of_dvd (NeZero.pos q) hq))]
  simp [seed, shift, hb, GSWBinaryRandomization.flip, MultiKeyAffine.maskedBit, ht]
  by_cases h : (A i 0).val % 2 = 1
  · simp [h, show ((A i 0).val + 1) % 2 ≠ 1 by omega]
  · simp [h, show ((A i 0).val + 1) % 2 = 1 by omega]

include hq in
theorem seed_uniform (n : ℕ) : evalDist (seed <$> ($ᵗ Masks q n 1)) = evalDist ($ᵗ Bits n) := by
  have ha (b : Bits n) :
      evalDist (seed <$> ($ᵗ Masks q n 1)) =
        evalDist ((fun A : Masks q n 1 ↦ GSWBinaryRandomization.flip b (seed A)) <$>
          ($ᵗ Masks q n 1)) := by
    let E := Equiv.addRight (shift (q := q) b)
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    simp only [E, Equiv.coe_addRight, seed_shift hq]
  conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits n) (by simp)]
  refine (evalDist_bind_congr' _ ha).trans ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Masks q n 1) (by simp)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using flip_uniform_evalDist (seed A)

def split (X : BatchTranscript (ZMod q) n (1+r)) :=
  let Y := TwoBlock.toTranscriptPair (TwoBlock.splitTranscript (firstSamples := 1)
    (secondSamples := r) X)
  (seed Y.1.1, Y.2)

include hq in
theorem split_law :
    evalDist (split <$> Twin.fixed χ (1+r) s) =
      evalDist (do
        let b ← $ᵗ Bits n
        let X ← Twin.fixed χ r s
        return (b,X)) := by
  have hs := evalDist_map_eq_of_evalDist_eq
    (TwoBlock.split_real_evalDist n 1 r (pure s) binaryEmbed χ)
    (fun z ↦ (seed (TwoBlock.toTranscriptPair z).1.1, (TwoBlock.toTranscriptPair z).2))
  simp only [LearningWithErrors.distr, embeddedBatchProblem, TwoBlock.problem,
    TwoBlock.heterogeneousProblem, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind] at hs
  simp only [split, Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine hs.trans ?_
  rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
  have hu := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (seed_uniform (n := n) hq)
    (fun b ↦ do
      let X ← Twin.fixed χ r s
      return (b,X))
  simp only [Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hu
  refine Eq.trans ?_ hu
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun B ↦ ?_
  simp only [TwoBlock.toTranscriptPair, Prod.snd_add]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
