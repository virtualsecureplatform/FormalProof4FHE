import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointEnergy

/-! # Separated coefficient families for simultaneous mask queries -/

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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × (ShortMasks k D × Z)
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

variable {β ι : Type} [AddCommGroup β]

structure Pattern (ι β : Type) [AddCommGroup β] where
  coeff : ι → β →+ Z
  step : Z
  separate : ∀ i j, i ≠ j → ∃ a, coeff i a = step + coeff j a

variable (P : Pattern k ι β) (v : Edge k → ZMod (radixSize k))

def motion (w : Fin N → ι) : β × Z →+ (ShortMasks k D × Z) where
  toFun a := (fun j i ↦ P.coeff (w i) a.1 * v j,a.2)
  map_zero' := by
    apply Prod.ext
    · funext j i
      simp
    rfl
  map_add' := by
    intros
    apply Prod.ext
    · funext j i
      simp [add_mul]
    rfl

def column (i : Fin N) : (ShortMasks k D × Z) :=
  (fun j ↦ Pi.single i (P.step * v j),0)

theorem split_motion (w : Fin N → ι) (i : Fin N) (x y : ι) (h : x ≠ y) :
    ∃ a, motion k P v (Function.update w i x) a =
      column k P v i + motion k P v (Function.update w i y) a := by
  obtain ⟨a,ha⟩ := P.separate x y h
  refine ⟨(a,0),Prod.ext ?_ (by simp [motion,column])⟩
  funext j l
  by_cases hl : l = i
  · subst l
    simp [motion,column,ha,add_mul]
  simp [motion,column,hl]


variable [Fintype β] [Fintype ι] [Nonempty ι]

theorem movement (f : (ShortMasks k D × Z) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (i : Fin N) :
    (𝔼 w, 𝔼 A, (delta (column k P v i) (line (motion k P v w) f) A)^2) ≤
      1 / (Fintype.card ι : ℝ) := by
  let g := fun w ↦ 𝔼 A, (delta (column k P v i) (line (motion k P v w) f) A)^2
  change (𝔼 w, g w) ≤ _
  rw [← slope_resample g i]
  apply Finset.expect_le Finset.univ_nonempty
  intro w _
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact energy _ _ (split_motion k P v w i) f hf

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
