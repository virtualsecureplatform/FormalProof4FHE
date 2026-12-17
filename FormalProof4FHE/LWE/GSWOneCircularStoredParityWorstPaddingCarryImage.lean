import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryMix

/-! # Only the image modulo two of a mask relation needs guessing -/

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

abbrev ParityLabels := Edge k → ZMod 2

def parityImage (hk : 1 ≤ k) (C : Relations k) : Labels k →+ ParityLabels k where
  toFun v j := parityHom k hk (∑ l, lower k (C j l) * v l)
  map_zero' := by funext j; simp
  map_add' v u := by funext j; simp [mul_add,Finset.sum_add_distrib]

def marginFits (X : System k) (C : Relations k) (b : ℕ) :=
  ∀ j, 2 * (loadRow k (C j) * b + spread k (mixMasks k X C j)) < D

def rounded (X : System k) : HighMasks k × Labels k :=
  (fun j i ↦ nearestDigit k ((X j).1 i),fun j ↦ nearestDigit k (X j).2)

theorem parity_of_mix (hk : 1 ≤ k) (s : Secret k) (X : System k)
    (C : Relations k) (d : Labels k) (b : ℕ) (hx : consistent k s X b)
    (ht : marginFits k X C b)
    (hd : parityImage k hk C (productBit k s) = parityImage k hk C d) :
    parityMatch k hk s (rounded k (mixSystem k X C d)).1 (rounded k (mixSystem k X C d)).2 := by
  intro j
  have he := nearest_row k s (mixSystem k X C d j) _ _ (mixed_error k s X C d b hx j) (ht j)
  have hz : parityHom k hk (∑ l, lower k (C j l) * (productBit k s l - d l)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,map_sub]
    exact sub_eq_zero.mpr (congrFun hd j)
  change parityHom k hk (nearestDigit k (mixSystem k X C d j).2) =
    parityHom k hk (productBit k s j + dotProduct (binaryEmbed s)
      (nearestDigit k ∘ (mixSystem k X C d j).1))
  rw [he,mixLabels,map_add,map_sub,hz,sub_zero,map_add]

noncomputable def rangeSize {I J : Type} [AddCommGroup I] [AddCommGroup J]
    [Fintype I] [Fintype J] (u : I →+ J) := Fintype.card u.range

noncomputable def imageCount (hk : 1 ≤ k) (C : Relations k) :=
  rangeSize (parityImage k hk C)

theorem guess_image {I J : Type} [AddCommGroup I] [AddCommGroup J]
    [Fintype I] [Fintype J] (u : I →+ J) (v : I) :
    (Fintype.card u.range : ℝ) *
      (𝔼 d : I, if u v = u d then (1:ℝ) else 0) = 1 := by
  have he (y : u.range) :
      (𝔼 d : I, if u v = u d then (1:ℝ) else 0) =
        𝔼 d : I, if y.val = u d then (1:ℝ) else 0 := by
    obtain ⟨z,hz⟩ := y.property
    apply Fintype.expect_equiv (Equiv.addRight (z-v))
    intro d
    rw [Equiv.coe_addRight,map_add,map_sub,hz]
    have h : u v = u d ↔ y.val = u d + (y.val - u v) := by
      constructor
      · intro e; rw [← e]; abel
      intro e
      exact sub_eq_zero.mp (by calc
        _ = y.val - (u d + (y.val - u v)) := by abel
        _ = 0 := sub_eq_zero.mpr e)
    simp only [h]
  calc
    _ = ∑ _y : u.range, 𝔼 d : I, if u v = u d then (1:ℝ) else 0 := by simp
    _ = ∑ y : u.range, 𝔼 d : I, if y.val = u d then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun y _ ↦ he y)
    _ = 1 := by
      rw [← Finset.expect_sum_comm]
      have ht (d : I) : (∑ y : u.range, if y.val = u d then (1:ℝ) else 0) = 1 := by
        let a : u.range := ⟨u d,d,rfl⟩
        have hh (y : u.range) : y.val = u d ↔ y = a := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
        simp [hh]
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
