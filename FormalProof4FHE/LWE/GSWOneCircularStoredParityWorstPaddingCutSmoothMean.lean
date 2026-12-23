import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothBox

/-! # Averaging independently sampled interval errors -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

abbrev Displacement := Secret k → Coefficients k → (NoiseT)

def smallMove (b : ℕ) (z : Displacement k) := ∀ s A, inBox k b (z s A)

noncomputable def smoothedRate (r : ℕ) (S : Finset (Fin N))
    (g : System k → Secret k) (z : Displacement k) :=
  expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k r) (fun x ↦
    mismatch k S g s (z s A + unpackBox k x) A))

private theorem exchangeBox {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _


theorem average_box (hk : 3 ≤ k) (a : Slots k) (r : ℕ) (S : Finset (Fin N))
    (g : System k → Secret k) :
    expectation (boxLaw k r) (fun x ↦
      rowMean k hk a (fun s e A ↦ mismatch k S g s (e + unpackBox k x) A)) =
    rowMean k hk a (fun s e A ↦ expectation (boxLaw k r)
      (fun x ↦ mismatch k S g s (e + unpackBox k x) A)) := by
  unfold rowMean
  rw [exchangeBox]
  apply congrArg (expectation _)
  funext s
  rw [exchangeBox]
  apply congrArg (expectation _)
  funext e
  simp only [expectation,Finset.expect_sum_comm,Finset.mul_expect]

theorem smooth_transfer (hk : 3 ≤ k) (a : Slots k) (r b : ℕ)
    (S : Finset (Fin N)) (g : System k → Secret k) (z : Displacement k)
    (hz : smallMove k b z) :
    Disclosure.Selective.Counts.share E₀ r (narrowPrecision k+b) * smoothedRate k r S g z ≤
    expectation (boxLaw k (r+(narrowPrecision k+b))) (fun x ↦
      rowMean k hk a (fun s e A ↦ mismatch k S g s (e + unpackBox k x) A)) := by
  rw [average_box]
  unfold smoothedRate rowMean
  rw [← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [Finset.mul_expect]
  refine le_trans (expectation_const (ProbComp.sampleIID (count k) (narrow k)) _).symm.le ?_
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    apply Finset.expect_le_expect
    intro A _
    refine box_slice k r b (rowNoise k hk a e) (z s A) ?_ (hz s A)
      (fun x ↦ mismatch k S g s x A) ?_
    · intro j
      exact (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (a j)))
    intro x
    unfold mismatch flag
    split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
