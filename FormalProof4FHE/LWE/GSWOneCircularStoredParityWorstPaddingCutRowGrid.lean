import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableFamily

/-! # Packing low residuals independently of the upper digits -/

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

def rowResidue (s : Secret k) (j : Edge k) (x : Equation k) :=
  folded k (residual k s (productBit k s j) x)

def closeRow (b : ℕ) (s : Secret k) (j : Edge k) (x : Equation k) :=
  (mag (rowResidue k s j x)).natAbs ≤ 2*b

theorem close_of_consistent (b : ℕ) (s : Secret k) (X : System k)
    (h : consistent k s X b) (j : Edge k) : closeRow k b s j (X j) := by
  let z := residual k s (productBit k s j) (X j)
  change (mag (lower k (z+z))).natAbs ≤ 2*b
  rw [two_mul]
  exact (lower_norm k _).trans ((centeredRepr_add_natAbs_le z z).trans
    (Nat.add_le_add (h j) (h j)))

def rowGrid (b d : ℕ) (i : Fin d) : T := ↑((2*b+1)*i.val)

theorem grid_spacing (b d : ℕ) (hd : (4*b+2)*d ≤ D)
    (i j : Fin d) (h : j < i) :
    4*b < (mag (folded k (rowGrid k b d i) - folded k (rowGrid k b d j))).natAbs := by
  have he (a : Fin d) : folded k (rowGrid k b d a) = (↑((4*b+2)*a.val) : Z) := by
    change lower k ((↑((2*b+1)*a.val) : T) + ↑((2*b+1)*a.val)) = _
    rw [← Nat.cast_add,map_natCast]
    congr 1
    ring
  have h₁ : 4*b+2 ≤ (4*b+2)*(i.val-j.val) :=
    Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h)
  have h₂ : (4*b+2)*(i.val-j.val) + (4*b+2) ≤ D := by
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (by omega : i.val-j.val+1 ≤ d)).trans hd
  rw [he,he,← Nat.cast_sub (Nat.mul_le_mul_left _ (show j.val ≤ i.val from h.le)),
    ← Nat.mul_sub,LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_natCast_of_lt (by omega)]
  omega

theorem row_grid_unique (b d : ℕ) (hd : (4*b+2)*d ≤ D)
    (x y : Equation k) (s : Secret k) (j : Edge k) (i i' : Fin d)
    (hx : closeRow k b s j x) (hy : closeRow k b s j y)
    (h : (x.1, x.2 + rowGrid k b d i) = (y.1, y.2 + rowGrid k b d i')) : i = i' := by
  have eq : rowResidue k s j x + folded k (rowGrid k b d i) =
      rowResidue k s j y + folded k (rowGrid k b d i') := by
    have ht := congrArg (rowResidue k s j) h
    simp only [rowResidue,residual,add_sub_right_comm,map_add] at ht ⊢
    exact ht
  have h₁ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hx hy)
  have h₂ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hy hx)
  rw [show rowResidue k s j x - rowResidue k s j y =
    folded k (rowGrid k b d i') - folded k (rowGrid k b d i) by
    exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))] at h₁
  rw [show rowResidue k s j y - rowResidue k s j x =
    folded k (rowGrid k b d i) - folded k (rowGrid k b d i') by
    exact sub_eq_sub_iff_add_eq_add.mpr (eq.symm.trans (add_comm _ _))] at h₂
  rcases lt_trichotomy i i' with ht|ht|ht
  · have := grid_spacing k b d hd i' i ht
    omega
  · exact ht
  have := grid_spacing k b d hd i i' ht
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
