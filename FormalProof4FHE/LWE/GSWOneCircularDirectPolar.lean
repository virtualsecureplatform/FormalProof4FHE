import FormalProof4FHE.LWE.GSWOneCircularTangentFreshFamily

/-! # Direct polarization on the complete fresh GSW batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWQuadraticPreimageGSW

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

def signal (s : Bits n) (S : Groups n) :=
  vecMul (binaryEmbed s) (Layout.affine g n p) + Layout.cross g n p (binaryEmbed s) -
    Layout.cross g n p (offset s S)

def observe (s : Bits n) (S : Groups n) (X : Raw) :=
  liftObserver g n p D (X.1, X.2 + signal g p s S)

def correction (y : Bits n) : Raw :=
  (Layout.affine g n p + derivative g p (binaryEmbed y), Layout.cross g n p (binaryEmbed y))

def translate (y : Bits n) (X : Raw) := liftObserver g n p D (X - correction g p y)

theorem public_zero (s : Bits n) (S : Groups n) (j : Fin p) :
    signal g p s S (Fin.castAdd (columns g n) j) = 0 := by
  unfold signal
  erw [Pi.sub_apply, Pi.add_apply]
  simp [Layout.affine, Layout.cross, vecMul, dotProduct]

theorem pair_shift (s : Bits n) (S : Groups n) (c : Fin (columns g n)) (j : Fin n)
    (h : (fullLayout g n).coordinate c = some j) (hj : j ≠ encryptedIndex g c) :
    signal g p s S (Fin.natAdd p c) - signal g p s ∅ (Fin.natAdd p c) =
      if encryptedIndex g c ∈ S ∧ j ∈ S then
        (fullLayout g n).weight c * sign s (encryptedIndex g c) * sign s j else 0 := by
  simp only [signal]
  erw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left]
  simp [Layout.cross, quadratic, h, hj, dotProduct, mulVec, mul_ite]
  by_cases hi : encryptedIndex g c ∈ S <;> by_cases hk : j ∈ S <;>
    simp [offset, hi, hk]; ring

theorem unchanged (s : Bits n) (S : Groups n) (c : Fin (columns g n))
    (h : (fullLayout g n).coordinate c = none ∨
        (fullLayout g n).coordinate c = some (encryptedIndex g c)) :
    signal g p s S (Fin.natAdd p c) = signal g p s ∅ (Fin.natAdd p c) := by
  unfold signal
  erw [Pi.sub_apply, Pi.sub_apply]
  rcases h with h | h <;> simp [Layout.cross, quadratic, h, dotProduct, mulVec]

theorem singleton_signal (s : Bits n) (S : Groups n) (hs : S.card ≤ 1) :
    signal g p s S = signal g p s ∅ := by
  funext i
  refine Fin.addCases (m := p) (n := columns g n) (fun j ↦ ?_) (fun c ↦ ?_) i
  · rw [public_zero, public_zero]
  cases h : (fullLayout g n).coordinate c with
  | none => exact unchanged g p s S c (Or.inl h)
  | some j =>
    by_cases hj : j = encryptedIndex g c
    · exact unchanged g p s S c (Or.inr (hj ▸ h))
    have hn : ¬ (encryptedIndex g c ∈ S ∧ j ∈ S) :=
      fun hh ↦ hj (Finset.card_le_one.mp hs _ hh.2 _ hh.1)
    exact sub_eq_zero.mp ((pair_shift g p s S c j h hj).trans (ite_eq_right hn))

theorem phase (s : Bits n) (S : Groups n) :
    signal g p s S = vecMul (binaryEmbed s) (correction g p (guessAt s S)).1 -
      (correction g p (guessAt s S)).2 := by
  have hs : offset (q := q) s S + binaryEmbed (guessAt s S) = binaryEmbed s := by
    rw [← guess_offset, guesses]; abel
  have h := polar g p (offset s S) (binaryEmbed (guessAt s S))
  rw [hs] at h
  simp only [signal, correction, vecMul_add, h]
  abel

theorem real_law (s : Bits n) (S : Groups n) :
    evalDist (Twin.fixed χ M s >>= translate g p D (guessAt s S)) =
      evalDist (Twin.fixed χ M s >>= observe g p D s S) := by
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let E := Equiv.subRight (correction g p (guessAt s S)).1
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hE : E A = A - (correction g p (guessAt s S)).1 := rfl
  unfold translate observe
  rw [hE, vecMul_sub, phase, show (A, vecMul (binaryEmbed s) A + f) -
      correction g p (guessAt s S) = (A - (correction g p (guessAt s S)).1,
      vecMul (binaryEmbed s) A + f - (correction g p (guessAt s S)).2) from rfl]
  congr 3
  dsimp only
  abel

theorem uniform_law (y : Bits n) :
    evalDist (($ᵗ Raw) >>= translate g p D y) = evalDist (($ᵗ Raw) >>= liftObserver g n p D) := by
  let E := Equiv.subRight (correction g p y)
  exact evalDist_bind_bijective_uniform_cross E E.bijective _

noncomputable def curve (S : Groups n) :=
  𝔼 s, (score (Twin.fixed χ M s) (observe g p D s S) -
    score (Twin.fixed χ M s) (liftObserver g n p D))

theorem origin : |curve g p χ D ∅| = advantage g n p χ D := by
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (real_normalized g n p χ) D
  have he : evalDist (real g n p χ >>= D) = evalDist (do
      let s ← $ᵗ Bits n
      Twin.fixed χ M s >>= observe g p D s ∅) := by
    refine hr.trans ?_
    simp only [fixedRealView, GSWBinaryRandomization.realView, Twin.fixed, bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    have h := Layout.signal_eq g n p s
    unfold GSWMixedStoredView.shape GSWMixedStoredView.weight at h
    have hz : (offset s ∅ : Vec q n) = 0 := by ext; simp [offset]
    rw [h]
    have hc : Layout.cross g n p 0 = 0 := by
      funext j
      unfold Layout.cross
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
    simp [observe, liftObserver, signal, hz, hc, add_comm, add_left_comm]
  have hu : evalDist (zero g n p χ >>= D) = evalDist (do
      let s ← $ᵗ Bits n
      Twin.fixed χ M s >>= liftObserver g n p D) := by
    simp [zero, LearningWithErrors.distr, binary, embeddedBatchProblem, Twin.fixed, liftObserver,
      monad_norm]
    rw [evalDist_bind_bind_swap]
  unfold advantage ProbComp.boolDistAdvantage curve score
  rw [probOutput_congr rfl he, probOutput_congr rfl hu,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
