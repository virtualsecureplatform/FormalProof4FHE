import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDecision

/-! # Independent LWE secret with errors from a binary cut code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

def cutBody (C : Coefficients k) (x : VectorT) (e : NoiseT) (v : Edge k → Bool) : NoiseT :=
  fun j ↦ dotProduct (C j) x - (if v j then halfDigit k else 0) + e j

noncomputable def cutNormalize (U : Square) (C : Coefficients k) (y : VectorT)
    (z : NoiseT) : System k :=
  fun j ↦ ((normalize k U C y z j).1 - incident k j, (normalize k U C y z j).2)

theorem cut_normalized (U : Square) (hu : IsUnit U) (C : Coefficients k) (x : VectorT)
    (s : Secret k) (e : NoiseT) (v : Edge k → Bool) :
    cutNormalize k U C (firstBody k U x s) (cutBody k C x e v) =
      cutSystem k (normalMasks k U C) s e v := by
  funext j
  refine Prod.ext rfl ?_
  simp only [cutNormalize,normalize,firstBody,cutBody,cutSystem,dotProduct_add]
  rw [dotProduct_comm (binaryEmbed s),normalMasks,neg_dotProduct,
    ← dotProduct_mulVec,mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]
  abel

noncomputable def cutTest (F : System k → Bool) (U : Square) (C : Coefficients k)
    (y : VectorT) (z : NoiseT) : ℝ :=
  if IsUnit U ∧ F (cutNormalize k U C y z) = true then 1 else 0

noncomputable def cutGap (F : System k → Bool) (j : Edge k) (U : Square)
    (C : Coefficients k) (x : VectorT) (s : Secret k) (e : NoiseT) : ℝ :=
  let y := firstBody k U x s
  cutTest k F U C y (cutBody k C x e (cutBits k s)) -
    cutTest k F U C y (cutBody k C x e (toggle k j (cutBits k s)))

theorem cut_average (F : System k → Bool) (j : Edge k) (U : Square) (hu : IsUnit U)
    (x : VectorT) (s : Secret k) (e : NoiseT) :
    (𝔼 C, cutGap k F j U C x s e) = 𝔼 C, cutDecision k F j C s e := by
  apply Fintype.expect_equiv (normalEquiv k U hu)
  intro C
  simp only [cutGap,cutTest,hu,true_and,cut_normalized k U hu,cutDecision]
  rfl

noncomputable def cutMean (F : System k → Bool) (j : Edge k)
    (x : VectorT) (s : Secret k) (e : NoiseT) :=
  𝔼 U, 𝔼 C, cutGap k F j U C x s e

theorem cut_transfer (hk : 1 ≤ k) (g : System k → Secret k) (p : Picks k)
    (j : Edge k) (hp : ∀ a, p a ≠ j) (b : ℕ) (hb : 4*b < D)
    (hr : 2 * systemRisk k g p b ≤ 1)
    (x : VectorT) (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - 2 * systemRisk k g p b ≤ ((N:ℝ)+1) * cutMean k (accepts k g b) j x s e := by
  have hh := cut_decision_bound k hk g p j hp b hb s e he
  unfold cutMean
  apply leading_mass k hk _ _ (sub_nonneg.mpr hr)
  · intro U
    by_cases hu : IsUnit U
    · rw [cut_average k _ _ U hu]
      exact (sub_nonneg.mpr hr).trans hh
    simp [cutGap,cutTest,hu]
  intro U hu
  rw [cut_average k _ _ U hu]
  exact hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
