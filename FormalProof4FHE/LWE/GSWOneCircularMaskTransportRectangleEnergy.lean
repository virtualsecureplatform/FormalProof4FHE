import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleTotals

/-! # Conditional tests for a common guess of the hidden bits in each pair -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Restriction Interaction GSWSelfKey GSWSampling Prediction Parity Extrapolate Tangent Tangent.Clique

variable {q l n m d : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n)
  (χ : ProbComp (ZMod q))
local notation "ones" => (fun _ : Fin l ↦ true)

theorem fixed (K : Bits n → BatchTranscript (ZMod q) n m → ProbComp Bool) (a y : Bits l) :
    score (Twin.fixed χ m a) (extend e K y) =
      𝔼 b, score (Twin.fixed χ m (joinKey e (a,b))) (K (joinKey e (y,b))) := by
  have he : evalDist (Twin.fixed χ m a >>= extend e K y) =
      evalDist (do
        let b ← $ᵗ Bits l
        Twin.fixed χ m (joinKey e (a,b)) >>= K (joinKey e (y,b))) := by
    simp only [Twin.fixed, extend, bind_assoc, pure_bind]
    rw [rotate]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    conv_rhs => rw [← split_draw (maskPerm e ones ones b)]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    simp only [joinKey,Parity.phase,add_right_comm]
  unfold Extrapolate.score
  rw [probOutput_congr rfl he, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

variable (fit : d * (m*m) ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) l (errorCount g n p)
local notation "K" => liftObserver g n p D
local notation "Freq" => Bits n × Bits n

def controlAt (S T : Groups m) := control g p D (strip fit true S) (strip fit false T)

def branch (y : Bits l) (S T : Groups m) :=
  Extrapolate.signed 0 (extend e (controlAt fit g p D S T) y) (extend e (fun _ ↦ K) y)

theorem uniform_score (y : Bits l) (S T : Groups m) :
    score ($ᵗ Raw) (extend e (controlAt fit g p D S T) y) =
      score ($ᵗ Raw) (extend e (fun _ ↦ K) y) := by
  unfold Extrapolate.score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  rw [Paired.uniform,Paired.uniform]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold controlAt control Color.mix
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Bits n × Bits n)) (by simp)]
  exact evalDist_bind_congr' _ fun _ ↦ Grid.uniform_law _ _ _ _ _

noncomputable def entry (a y : Bits l) (w : Freq) :=
  𝔼 b, atSecret (joinKey e (y,b)) (response g p χ D (joinKey e (a,b))) w

theorem diagonal (w : Freq) :
    (𝔼 a, entry e χ g p D a a w) = amplitude g p χ D w := by
  unfold amplitude
  rw [← Fintype.expect_equiv (joinKey e) (fun z ↦
    atSecret (joinKey e z) (response g p χ D (joinKey e z)) w) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem conditional (a y : Bits l) (S T : Groups m) :
    2 * delta (Twin.fixed χ M a) ($ᵗ Raw) (branch e fit g p D y S T) =
      ∑ w : Freq, (entry e χ g p D a y w * Sides.avoid (touched fit true w.1) S) *
        Sides.avoid (touched fit false w.2) T := by
  rw [branch,delta_signed,delta,delta,uniform_score,sub_sub_sub_cancel_right,
    pow_zero,one_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), fixed, fixed,
    ← Finset.expect_sub_distrib]
  simp only [entry, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [← average fit S T (joinKey e (y,b)) (response g p χ D (joinKey e (a,b))),
    controlAt,control,Direct.Square.mix_score,← Finset.univ_product_univ,Finset.expect_product]
  simp only [response, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
