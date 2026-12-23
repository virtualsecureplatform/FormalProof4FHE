import FormalProof4FHE.LWE.GSWOneCircularStoredParityVote
import FormalProof4FHE.LWE.GSWOneCircularStoredParityUniform
import FormalProof4FHE.LWE.GSWOneCircularMaskCellAuxiliary

/-! # The parity correlation on one output of the actual stored key generator -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D
local notation "Key" => keygen (n := n) (p := p) g χ

def signal (s : Bits n) :=
  GSWBinaryRandomization.signal (shape g n p) (GSWMixedStoredView.weight g n p) (binaryEmbed s)

def predict (X : StoredView g n p) := predictor a K (readView g (maskingView g X))

noncomputable def signedBias :=
  expectation Key (fun x ↦ Span.bias (predict a g p D x.1) (Query.form x.2))

theorem mean {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) :
    signedBias a χ g p D =
      (𝔼 s, gap a K (draw χ s (signal g p s))) / (n+1:ℝ) := by
  rw [signedBias, expectation_congr_evalDist (keygen_realView_evalDist g χ), Span.bind_E,
    SquaredBias.expectation_uniform_eq_sum_div, Fintype.expect_eq_sum_div_card]
  have he (s : Bits n) :
      expectation (do
        let X ← fixedRealView (n := n) (p := p) g χ s
        return (storeTranscript g X,s))
        (fun x ↦ Span.bias (predict a g p D x.1) (Query.form x.2)) =
      gap a K (draw χ s (signal g p s)) / (n+1:ℝ) := by
    rw [← fixed_correlation a χ K hq hd s (signal g p s)]
    have hm : (do
        let X ← fixedRealView (n := n) (p := p) g χ s
        return (storeTranscript g X,s)) =
        ((fun X ↦ (storeTranscript g X,s)) <$> fixedRealView (n := n) (p := p) g χ s) := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hm, expectation_map]
    simp only [predict, readView_storeTranscript, correlation]
    rfl
  simp_rw [he]
  rw [← Finset.sum_div]
  ring

theorem real_mean :
    (Pr[= true | real g n p χ >>= D]).toReal =
      𝔼 s, (Pr[= true | draw χ s (signal g p s) >>= K]).toReal := by
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (real_normalized g n p χ) D)]
  simp only [bind_assoc, pure_bind]
  rw [average]
  rfl

variable (R rounds : ℕ)
local notation "W" => UniformInterval.sample q R rounds

theorem identity {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) :
    |(Pr[= true | real g n p W >>= D]).toReal - (Pr[= true | ideal g n p >>= D]).toReal -
      (n+1:ℝ) * signedBias a W g p D| ≤ Reduction.loss M R rounds (2^a) := by
  rw [mean a W g p D hq hd, mul_div_cancel₀ _ (by positivity), real_mean]
  unfold ideal
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    gap, Finset.expect_sub_distrib, sub_sub_sub_cancel_left]
  change |(𝔼 s, (Pr[= true | draw W s (signal g p s) >>= high a K]).toReal) -
    (Pr[= true | ($ᵗ Raw) >>= K]).toReal| ≤ _
  rw [← Finset.expect_const (s := Finset.univ (α := Bits n)) Finset.univ_nonempty
    (Pr[= true | ($ᵗ Raw) >>= K]).toReal, ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦
    high_uniform a K s (signal g p s) R rounds)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
