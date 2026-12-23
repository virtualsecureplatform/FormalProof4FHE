import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointOrbit

/-! # A one-unit decision problem for the correlated error distribution -/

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

/-- Fix the two endpoints to zero and one, respectively. -/
def anchor (j : Edge k) (s : Secret k) : Secret k :=
  Function.update (Function.update s j.val.2 true) j.val.1 false

def changeBit (j : Edge k) (s : Secret k) : Secret k :=
  Function.update (anchor k j s) j.val.1 true

theorem change_unit (j : Edge k) (s : Secret k) (U : Square) (x : VectorT) :
    firstBody k U x (changeBit k j s) =
      firstBody k U x (anchor k j s) + Pi.single j.val.1 1 := by
  funext i
  by_cases h : i = j.val.1
  · subst i
    simp [firstBody,changeBit,anchor,binaryEmbed]
  simp [firstBody,changeBit,binaryEmbed,h]

theorem anchor_distinct (hk : 1 ≤ k) (j : Edge k) (s : Secret k) :
    productBit k (anchor k j s) ≠ productBit k (changeBit k j s) := by
  intro h
  have ht := congrFun h j
  have hj := (ne_of_lt j.property).symm
  simp [productBit,changeBit,anchor,binaryEmbed,hj] at ht
  have hn := digit_separation k hk
  rw [← ht,map_zero,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min] at hn
  simp at hn
  exact NeZero.ne D hn.symm

theorem normalized_mixed (U : Square) (hu : IsUnit U) (C : Coefficients k)
    (x : VectorT) (s t : Secret k) (e : NoiseT) :
    normalize k U C (firstBody k U x s) (restBody k C x t e) =
      labelled k (normalMasks k U C) s e (productBit k t) := by
  funext j
  refine Prod.ext rfl ?_
  simp only [normalize,firstBody,restBody,shiftedError,labelled,dotProduct_add]
  rw [dotProduct_comm (binaryEmbed s),normalMasks,neg_dotProduct,
    ← dotProduct_mulVec,mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]
  abel

noncomputable def firstErrorTest (F : System k → Bool) (U : Square) (C : Coefficients k)
    (y : VectorT) (z : NoiseT) : ℝ :=
  if IsUnit U ∧ F (normalize k U C y z) = true then 1 else 0

noncomputable def firstErrorGap (F : System k → Bool) (j : Edge k) (U : Square)
    (C : Coefficients k) (x : VectorT) (s : Secret k) (e : NoiseT) : ℝ :=
  let y := firstBody k U x (anchor k j s)
  let z := restBody k C x (anchor k j s) e
  firstErrorTest k F U C y z - firstErrorTest k F U C (y + Pi.single j.val.1 1) z

theorem unit_gap_exact (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k) (b : ℕ)
    (j : Edge k) (U : Square) (hu : IsUnit U) (C : Coefficients k)
    (h : recognizes k F p b (restrictMasks k p (normalMasks k U C)))
    (x : VectorT) (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    firstErrorGap k F j U C x s e = 1 := by
  unfold firstErrorGap firstErrorTest
  dsimp only
  rw [← change_unit,normalized_mixed k U hu,normalized_mixed k U hu]
  simp only [hu,true_and,h _ rfl _ e he,anchor_distinct k hk j s,ite_true,ite_false,sub_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
