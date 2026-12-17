import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalFamily

/-! # Scoring the prediction experiment on actual key generation -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open GSWSampling GSWSelfKey Prediction Restriction Interaction GSWQuadraticPreimageGSW Extrapolate
  BinaryGuessCheck

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

open GSWStoredSecurityView GSWMixedStoredView
variable (D : Observer g n p) (χ : ProbComp (ZMod q))

def predictStored (v : Fin n) (X : StoredView g n p) :=
  guess g p D v (readView g (maskingView g X))

def game [NeZero n] : ProbComp Bool := do
  let x ← keygen (n := n) (p := p) g χ
  let v ← $ᵗ Fin n
  let b ← predictStored g p D v x.1
  return decide (b = x.2 v)

theorem key_law (s : Bits n) :
    evalDist (fixedRealView (n := n) (p := p) g χ s) = evalDist (key g p χ s) := by
  simp only [fixedRealView, GSWBinaryRandomization.realView, Twin.fixed, key, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have h := Layout.signal_eq g n p s
  unfold GSWMixedStoredView.shape GSWMixedStoredView.weight at h
  have hz : (offset s ∅ : Fin n → ZMod q) = 0 := by ext; simp [offset]
  rw [h]
  have hc : Layout.cross g n p 0 = 0 := by
    funext j
    unfold Layout.cross
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
  simp [signal, hz, hc, add_comm, add_left_comm]

theorem wins (s : Bits n) (v : Fin n) :
    (Pr[= true | (do
      let X ← fixedRealView (n := n) (p := p) g χ s
      let b ← predictStored g p D v (storeTranscript g X)
      return decide (b = s v) : ProbComp Bool)]).toReal = success g p D χ s v := by
  simp only [predictStored, readView_storeTranscript]
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (key_law g p χ s) (guess g p D v)
  unfold success
  rw [← probOutput_congr rfl h]
  have he : evalDist ((fun b ↦ decide (b = s v)) <$> (fixedRealView g χ s >>= guess g p D v)) =
      evalDist (do
        let X ← fixedRealView g χ s
        let b ← guess g p D v X
        return decide (b = s v)) := by simp [monad_norm]
  rw [← probOutput_congr rfl he, probOutput_map, ← probEvent_eq_eq_probOutput]
  simp

theorem game_eq [NeZero n] :
    (Pr[= true | game g p D χ]).toReal - 1/2 = bias g p D χ := by
  unfold game
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (keygen_realView_evalDist g χ) _)]
  simp only [bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, ← Fintype.expect_eq_sum_div_card]
  unfold bias
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  congr 1
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun v _ ↦ wins g p D χ s v

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
